import Mathlib
import Q476.GeomCurveKernel
import Q476.GeomArithmeticBridge
import Q476.GeomBridge

/-! A common degree for the finitely many components of the return graph.
The degree parameter and the return window are chosen together. -/

namespace Q476.GeomReturnGraph

open GeomCurveKernel GeomArithmeticBridge

def length (d Δ : ℕ) := 2 * d * Δ + 1

def slope (d Δ b : ℕ) := b ^ (length d Δ) * (2 * d * Δ) + 1

theorem growth_gap (d Δ b : ℕ) (hb : 1 ≤ b) :
    slope d Δ b < (2*b) ^ (length d Δ) :=
  Growth.growth_gap_of_degree hb (GeomBridge.sufficient_length (2*d*Δ))

/-- The second projection is allowed to contract the component. -/
theorem dimension_gap (d Δ b first second : ℕ)
    (hfirst : 1 ≤ first) (hsecond : second ≤ b ^ (length d Δ) * Δ) :
    (d - 1) * (1 + 1) * second < slope d Δ b * first + second := by
  have h := pair_gap_after_pivot d b (length d Δ) Δ first second hfirst hsecond
  rw [show slope d Δ b = 2 * d * b ^ (length d Δ) * Δ + 1 by unfold slope; ring]
  exact h

variable {K L : Type*} [Field K] [Field L] {d : ℕ} {T : Type*} [Fintype T]

/-- A successful pointwise test over the given algebraic closure. -/
def Valid (p : GeomArithmeticBridge.Vector L d 1) (m : ℕ)
    (x y : Fin d → L) : Prop :=
  vector p ![x] y ≠ 0 ∧
    ∀ i j, vector p ![x] y i * y j ^ (m * (1+1)) =
      vector p ![x] y j * y i ^ (m * (1+1))

variable (Z : T → Type*) (x y : ∀ t, Z t → Fin d → L)

/-- Taking the maximum of the thresholds works even when there is no
positive-dimensional component in the return graph. -/
theorem common_degree (B : ℕ)
    (data : ∀ t, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ p : GeomArithmeticBridge.Vector L d 1,
        (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d) (p j) m ![B]) ∧
        (∀ z i j, vector p ![x t z] (y t z) i * y t z j ^ (m * (1+1)) =
          vector p ![x t z] (y t z) j * y t z i ^ (m * (1+1))) ∧
        {z | vector p ![x t z] (y t z) = 0}.Finite)
    (isolated : Set ((Fin d → L) × (Fin d → L))) (hfinite : isolated.Finite) :
    ∃ (m : ℕ) (P : T → GeomArithmeticBridge.Vector L d 1)
      (exceptional : Set ((Fin d → L) × (Fin d → L))),
      0 < m ∧
      (∀ t j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d) (P t j) m ![B]) ∧
      exceptional.Finite ∧ isolated ⊆ exceptional ∧
      ∀ t z, (x t z, y t z) ∉ exceptional → Valid (P t) m (x t z) (y t z) := by
  classical
  choose N hN using data
  let m := Finset.univ.sup N + 1
  have hm (t : T) : N t ≤ m :=
    (Finset.le_sup (f := N) (Finset.mem_univ t)).trans (Nat.le_succ _)
  choose P hP hcross hbad using fun t => hN t m (hm t)
  let bad := ⋃ t : T, (fun z => (x t z, y t z)) ''
    {z | vector (P t) ![x t z] (y t z) = 0}
  have hbad' : bad.Finite :=
    Set.finite_iUnion fun t => (hbad t).image (fun z => (x t z, y t z))
  refine ⟨m, P, isolated ∪ bad, Nat.succ_pos _, hP, hfinite.union hbad',
    Set.subset_union_left, ?_⟩
  intro t z hout
  refine ⟨?_, hcross t z⟩
  intro hz
  exact hout (Or.inr (Set.mem_iUnion.mpr ⟨t,z,hz,rfl⟩))

/-- A geometric equation on a chart is a valid input to the arithmetic
descent test for every point over the given number field. -/
theorem detects_of_valid (φ : K →+* L) (P : T → GeomArithmeticBridge.Vector L d 1)
    {m : ℕ} {u v : Fin d → K} (t : T)
    (h : Valid (P t) m (φ ∘ u) (φ ∘ v)) :
    Detects φ P (m * (1+1)) ![u] v := by
  have heq : φ ∘ GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![u] v =
      GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![φ ∘ u] (φ ∘ v) := by
    funext i
    rcases i with ⟨i, a⟩ | j
    · fin_cases i
      rfl
    · rfl
  unfold Detects
  rw [heq]
  exact ⟨t, h⟩

end Q476.GeomReturnGraph
