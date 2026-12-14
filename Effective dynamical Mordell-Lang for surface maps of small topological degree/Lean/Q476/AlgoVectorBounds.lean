import Q476.AlgoVectorEncode
import Q476.AlgoSparse
import Q476.GrowthBasisTest
import Q476.GrowthCoeff

/-! Use the actual support, after cancellation, to check degrees and integrality.
The sum of the per-coefficient bounds works at every infinite place. -/

namespace Q476.Algo.VectorCert

open NumberField Growth

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {n d : ℕ}

def entryTest (t : RationalTable K) (c : Fin n → ℕ) (m : ℕ)
    (p : PolyExpr (Vars n d) K) : Bool :=
  decide (∀ a ∈ p.support,
    ((∀ i : Fin n, (∑ j : Fin d, a (.inl ⟨i, j⟩)) = m * c i) ∧
      (∑ j : Fin d, a (.inr j)) = m) ∧ t.integral (p.coeff a) = true)

theorem entryTest_iff (t : RationalTable K) (c : Fin n → ℕ) (m : ℕ)
    (p : PolyExpr (Vars n d) K) :
    entryTest t c m p = true ↔
      GeomLocal.HasDegrees (D := fun _ : Fin n => Fin d) p.toMv m c ∧
      ∀ a ∈ p.toMv.support, IsIntegral ℤ (p.toMv.coeff a) := by
  simp only [entryTest, decide_eq_true_eq, PolyExpr.support_eq, PolyExpr.coeff_eq,
    RationalTable.integral_iff, GeomLocal.HasDegrees]
  exact ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
    fun h a ha => ⟨h.1 a ha, h.2 a ha⟩⟩

def test (t : RationalTable K) (ps : List (Form K n d)) (c : Fin n → ℕ) (m : ℕ) : Bool :=
  validate (entryTest t c m) ps

theorem test_iff (t : RationalTable K) (ps : List (Form K n d)) (c : Fin n → ℕ) (m : ℕ) :
    test t ps c m = true ↔ ∀ p ∈ ps, ∀ j,
      GeomLocal.HasDegrees (D := fun _ : Fin n => Fin d) (p j).toMv m c ∧
      ∀ a ∈ (p j).toMv.support, IsIntegral ℤ ((p j).toMv.coeff a) := by
  simp only [test, validate_iff, entryTest_iff]

theorem Encodes.test_eq_true {ι : Type*} {P : ι → Fin d → MvPolynomial (Vars n d) K}
    {ps : List (Form K n d)} (h : Encodes ps P) (t : RationalTable K)
    (c : Fin n → ℕ) (m : ℕ)
    (hd : ∀ i j, GeomLocal.HasDegrees (D := fun _ : Fin n => Fin d) (P i j) m c)
    (hi : ∀ i j, ∀ a ∈ (P i j).support, IsIntegral ℤ ((P i j).coeff a)) :
    test t ps c m = true := by
  apply (test_iff t ps c m).mpr
  intro p hp j
  obtain ⟨i, he⟩ := h.1 p hp
  rw [he j]
  exact ⟨hd i j, hi i j⟩

variable (codes : NumberFieldCodes K)

def entryBound (p : PolyExpr (Vars n d) K) : ℕ :=
  ∑ a ∈ p.support, codes.coeffBound [p.coeff a]

theorem entryBound_le (p : PolyExpr (Vars n d) K) (v : InfinitePlace K) :
    (∑ a ∈ p.toMv.support, v (p.toMv.coeff a)) ≤ (entryBound codes p : ℝ) := by
  simp only [entryBound, Nat.cast_sum, PolyExpr.support_eq, PolyExpr.coeff_eq]
  exact Finset.sum_le_sum fun a _ =>
    codes.le_coeffBound [p.toMv.coeff a] (by simp) v

def bound : List (Form K n d) → ℕ
  | [] => 1
  | p :: ps => (∑ j, entryBound codes (p j)) + bound ps

theorem bound_pos (ps : List (Form K n d)) : 0 < bound codes ps := by
  induction ps with
  | nil => simp [bound]
  | cons p ps ih => rw [bound]; omega

theorem entry_le_bound (ps : List (Form K n d)) (p : Form K n d) (hp : p ∈ ps) (j : Fin d) :
    entryBound codes (p j) ≤ bound codes ps := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    rw [bound]
    rcases List.mem_cons.mp hp with rfl | hp
    · apply le_trans _ (Nat.le_add_right _ _)
      exact Finset.single_le_sum (f := fun i => entryBound codes (p i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    · exact (ih hp).trans (Nat.le_add_left _ _)

theorem test_valid (t : RationalTable K) (ps : List (Form K n d)) (c : Fin n → ℕ) (m : ℕ)
    (h : test t ps c m = true) : Valid ps c m (bound codes ps : ℝ) := by
  intro p hp j
  obtain ⟨hd, hi⟩ := (test_iff t ps c m).mp h p hp j
  refine ⟨hd, hi, fun v => (entryBound_le codes (p j) v).trans ?_⟩
  exact_mod_cast entry_le_bound codes ps p hp j

end Q476.Algo.VectorCert
