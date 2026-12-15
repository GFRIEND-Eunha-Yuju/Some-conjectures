import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Algebra.Basic

namespace Q478.Arith

/-- A positive lower bound for normalized section counts along unbounded degrees. -/
def BigGrowth (h : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ j ^ n ≤ C * h j

variable {F A : Type*} [Field F] [CommRing A] [IsDomain A] [Algebra F A]

/-- Sections are represented in one integral domain using rational trivializations. -/
theorem section_finrank_le (U V : Submodule F A) [Module.Finite F V]
    {s : A} (hs : s ≠ 0) (hmul : ∀ x ∈ U, s * x ∈ V) :
    Module.finrank F U ≤ Module.finrank F V := by
  let f : U →ₗ[F] V :=
    { toFun := fun x => ⟨s * x.val, hmul x.val x.property⟩
      map_add' := fun x y => Subtype.ext (mul_add s x.val y.val)
      map_smul' := fun a x => Subtype.ext (Algebra.mul_smul_comm a s x.val) }
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y h
  exact Subtype.ext (mul_left_cancel₀ hs (congrArg (fun z : V => z.val) h))

/-- The geometric inputs are closure under section multiplication and the
Hilbert lower bound for the hyperplane series. -/
theorem bigGrowth_of_section (H K : ℕ → Submodule F A)
    [∀ j, Module.Finite F (K j)] {s : A} {m n c k₀ : ℕ}
    (hs : s ≠ 0) (hm : 0 < m)
    (hmul : ∀ k, ∀ x ∈ H k, s ^ k * x ∈ K (k * m))
    (hc : 0 < c) (hh : ∀ k ≥ k₀, k ^ n ≤ c * Module.finrank F (H k)) :
    BigGrowth (fun j => Module.finrank F (K j)) n := by
  refine ⟨m ^ n * c, Nat.mul_pos (pow_pos hm n) hc, fun N => ?_⟩
  let k := max k₀ N
  refine ⟨k * m, (le_max_right k₀ N).trans (Nat.le_mul_of_pos_right k hm), ?_⟩
  have hr := section_finrank_le (H k) (K (k * m)) (pow_ne_zero k hs) (hmul k)
  rw [mul_pow, Nat.mul_comm (k ^ n), Nat.mul_assoc (m ^ n) c]
  exact Nat.mul_le_mul_left _ ((hh k (le_max_left k₀ N)).trans (Nat.mul_le_mul_left c hr))

end Q478.Arith
