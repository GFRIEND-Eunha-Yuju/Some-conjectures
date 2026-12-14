import Q472.PolynomialCase.Samples
import Q472.PolynomialCase.Bound
import Q472.PolynomialCase.Composition

/-!
Search a simultaneous polynomial zero set. The test additionally checks
the integer parameter. A full rational identity activates a separate
decision on the parameter lattice.
-/

namespace Q472.PolynomialCase.Scan

variable {J : Type*} [Fintype J]

def limit (D : ℕ) (p : J → ℚ → ℚ) : ℕ :=
  Finset.univ.sup (fun j => Bound.cutoff D (p j))

def run (D : ℕ) (p : J → ℚ → ℚ) (test : ℕ → Bool) (full : Bool) : Bool :=
  if ∀ j, Samples.zero D (p j) = true then full
  else decide (∃ n : Fin (limit D p + 1), test n.val = true)

theorem run_iff (D : ℕ) (p : J → ℚ → ℚ) (test : ℕ → Bool) (full : Bool)
    (hd : ∀ j, Composition.HasDegree (p j) D)
    (hnecessary : ∀ n : ℕ, test n = true → ∀ j, p j n = 0)
    (hfull : (∀ j t, p j t = 0) → (full = true ↔ ∃ n, test n = true)) :
    run D p test full = true ↔ ∃ n, test n = true := by
  unfold run
  split
  · rename_i hall
    apply hfull
    intro j
    obtain ⟨q, hq, he⟩ := hd j
    exact (Samples.zero_iff D (p j) q hq he).mp (hall j)
  · rename_i hnot
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n.val, hn⟩
    · rintro ⟨n, hn⟩
      obtain ⟨j, hj⟩ := not_forall.mp hnot
      obtain ⟨q, hq, he⟩ := hd j
      have hne : q ≠ 0 := by
        intro hz
        apply hj
        apply (Samples.zero_iff D (p j) q hq he).mpr
        intro t
        rw [← he, hz, Polynomial.eval_zero]
      have hb : n ≤ limit D p := by
        exact (Bound.root_le D (p j) q hq he hne n (hnecessary n hn j)).trans
          (Finset.le_sup (f := fun i => Bound.cutoff D (p i)) (Finset.mem_univ j))
      exact ⟨⟨n, Nat.lt_succ_of_le hb⟩, hn⟩

end Q472.PolynomialCase.Scan
