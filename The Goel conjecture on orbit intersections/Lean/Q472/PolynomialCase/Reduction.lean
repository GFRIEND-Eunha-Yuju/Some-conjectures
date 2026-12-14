import Q472.PolynomialCase.Scan
import Q472.PolynomialCase.Affine

/-!
The two readers give m = f(n) and n = g(m) after choosing representative
indices. Keeping the vector equations in the scan allows the identity
case to be solved entirely by one affine lattice intersection.
-/

namespace Q472.PolynomialCase.Reduction

variable {r : ℕ} (P Q : ℚ → Fin r → ℚ) (f g : ℚ → ℚ)

def equations : Option (Fin r) → ℚ → ℚ
  | none => fun t => g (f t) - t
  | some i => fun t => Q (f t) i - P t i

def test (n : ℕ) : Bool :=
  decide (g (f n) = (n : ℚ) ∧ Q (f n) = P n ∧ (((f n).num.toNat : ℕ) : ℚ) = f n)

theorem test_iff (n : ℕ) :
    test P Q f g n = true ↔
      g (f n) = (n : ℚ) ∧ Q (f n) = P n ∧ ∃ m : ℕ, (m : ℚ) = f n := by
  rw [test, decide_eq_true_eq]
  constructor
  · rintro ⟨h, e, hm⟩
    exact ⟨h, e, _, hm⟩
  · rintro ⟨h, e, m, hm⟩
    refine ⟨h, e, ?_⟩
    rw [← hm]
    simp

def run (D E : ℕ) : Bool :=
  Scan.run (D * E + D + 1) (equations P Q f g) (test P Q f g)
    (Affine.run (f 1 - f 0) (f 0))

theorem run_iff (D E : ℕ)
    (hP : ∀ i, Composition.HasDegree (fun t => P t i) D)
    (hQ : ∀ i, Composition.HasDegree (fun t => Q t i) E)
    (hf : Composition.HasDegree f D) (hg : Composition.HasDegree g E)
    (hread : ∀ n m : ℕ, P n = Q m →
      ∃ i j : ℕ, P i = Q j ∧ f i = (j : ℚ) ∧ g j = (i : ℚ)) :
    run P Q f g D E = true ↔ ∃ n m : ℕ, P n = Q m := by
  have hd : ∀ j, Composition.HasDegree (equations P Q f g j) (D * E + D + 1) := by
    rintro (_ | i)
    · exact Composition.left_residual hf hg
    · exact Composition.coordinate_residual hf (hP i) (hQ i)
  have hnecessary (n : ℕ) (h : test P Q f g n = true) :
      ∀ j, equations P Q f g j (n : ℚ) = 0 := by
    obtain ⟨h1, h2, _⟩ := (test_iff P Q f g n).mp h
    rintro (_ | i)
    · exact sub_eq_zero.mpr h1
    · exact sub_eq_zero.mpr (congrFun h2 i)
  have hfull (h : ∀ j t, equations P Q f g j t = 0) :
      Affine.run (f 1 - f 0) (f 0) = true ↔ ∃ n, test P Q f g n = true := by
    have hid (t : ℚ) : g (f t) = t := sub_eq_zero.mp (h none t)
    have he (t : ℚ) : Q (f t) = P t := by
      funext i
      exact sub_eq_zero.mp (h (some i) t)
    have ha := Composition.affine_of_leftInverse hf hg hid
    rw [Affine.run_iff]
    constructor
    · rintro ⟨n, m, hm⟩
      exact ⟨n, (test_iff P Q f g n).mpr ⟨hid n, he n, m, hm.trans (ha n).symm⟩⟩
    · rintro ⟨n, hn⟩
      obtain ⟨_, _, m, hm⟩ := (test_iff P Q f g n).mp hn
      exact ⟨n, m, hm.trans (ha n)⟩
  unfold run
  rw [Scan.run_iff _ _ _ _ hd hnecessary hfull]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨_, he, m, hm⟩ := (test_iff P Q f g n).mp hn
    exact ⟨n, m, he.symm.trans (congrArg Q hm.symm)⟩
  · rintro ⟨n, m, he⟩
    obtain ⟨i, j, hij, hfi, hgj⟩ := hread n m he
    refine ⟨i, (test_iff P Q f g i).mpr ?_⟩
    rw [hfi]
    exact ⟨hgj, hij.symm, j, rfl⟩

end Q472.PolynomialCase.Reduction
