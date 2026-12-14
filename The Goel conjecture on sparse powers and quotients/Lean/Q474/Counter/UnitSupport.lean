import Q474.Counter.Initial
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Group.Int

/-! Units of a group algebra whose exponents are separated by integral weights. -/

namespace Q474.Counter

open AddMonoidAlgebra

variable {K A ι : Type*} [Field K] [AddCommGroup A]

/-- The maximum weight of the identity is zero. -/
private theorem weightIndex_one (w : A →+ ℤ) :
    weightIndex w (1 : AddMonoidAlgebra K A) = 0 := by
  classical
  obtain ⟨a, ha, he⟩ := weightIndex_attained w (one_ne_zero : (1 : AddMonoidAlgebra K A) ≠ 0)
  have h : a = 0 := by
    by_contra hn
    exact Finsupp.mem_support_iff.mp ha (by simp [one_def, Ne.symm hn])
  rw [← he, h, map_zero]

/-- Fix a term of the inverse. For each weight and its negative, the sum of
its weight and that of any term of the unit is bounded above by zero. -/
theorem weight_eq_of_isUnit [NoZeroDivisors (AddMonoidAlgebra K A)] (w : A →+ ℤ)
    {p : AddMonoidAlgebra K A} (hp : IsUnit p) {a b : A}
    (ha : a ∈ p.coeff.support) (hb : b ∈ p.coeff.support) : w a = w b := by
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨c, hc, _⟩ := weightIndex_attained w (u⁻¹).ne_zero
  have bound (v : A →+ ℤ) (x : A) (hx : x ∈ (u : AddMonoidAlgebra K A).coeff.support) :
      v x + v c ≤ 0 := by
    have h := add_le_add (le_weightIndex v (u : AddMonoidAlgebra K A) x hx)
      (le_weightIndex v (u⁻¹ : (AddMonoidAlgebra K A)ˣ).val c hc)
    have hprod : (u : AddMonoidAlgebra K A) * (↑(u⁻¹) : AddMonoidAlgebra K A) = 1 :=
      u.val_inv
    rw [← weightIndex_mul v u.ne_zero (u⁻¹).ne_zero, hprod, weightIndex_one] at h
    exact h
  have eq (x : A) (hx : x ∈ (u : AddMonoidAlgebra K A).coeff.support) : w x + w c = 0 := by
    have h := bound w x hx
    have hneg := bound (-w) x hx
    change -(w x) + -(w c) ≤ 0 at hneg
    omega
  exact add_right_cancel ((eq a ha).trans (eq b hb).symm)

/-- The coordinate map embeds the exponent group into a product of copies of
the integers, which has the unique sums property. -/
theorem uniqueSums_of_separating_weights (coord : ι → A →+ ℤ)
    (sep : ∀ x y, x ≠ y → ∃ i, coord i x ≠ coord i y) : UniqueSums A := by
  let φ : A →ₙ+ (ι → ℤ) := {
    toFun := fun a i => coord i a
    map_add' := fun a b => funext fun i => map_add (coord i) a b }
  have hinj : Function.Injective φ := by
    intro x y h
    by_contra hne
    obtain ⟨i, hi⟩ := sep x y hne
    exact hi (congrFun h i)
  exact UniqueSums.of_injective_addHom φ hinj inferInstance

theorem unit_support_subsingleton (coord : ι → A →+ ℤ)
    (sep : ∀ x y, x ≠ y → ∃ i, coord i x ≠ coord i y)
    {p : AddMonoidAlgebra K A} (hp : IsUnit p) {x y : A}
    (hx : x ∈ p.coeff.support) (hy : y ∈ p.coeff.support) : x = y := by
  let _ : UniqueSums A := uniqueSums_of_separating_weights coord sep
  by_contra hne
  obtain ⟨i, hi⟩ := sep x y hne
  exact hi (weight_eq_of_isUnit (coord i) hp hx hy)

theorem unit_support_singleton (coord : ι → A →+ ℤ)
    (sep : ∀ x y, x ≠ y → ∃ i, coord i x ≠ coord i y)
    {p : AddMonoidAlgebra K A} (hp : IsUnit p) : ∃ a : A, p.coeff.support = {a} := by
  obtain ⟨a, ha, _⟩ := weightIndex_attained (0 : A →+ ℤ) hp.ne_zero
  refine ⟨a, Finset.ext fun x => ?_⟩
  rw [Finset.mem_singleton]
  exact ⟨fun hx => unit_support_subsingleton coord sep hp hx ha, fun h => h.symm ▸ ha⟩

/-- A nonzero polynomial supported at one exponent has an explicit inverse. -/
theorem isUnit_of_support_subsingleton {p : AddMonoidAlgebra K A} (hp : p ≠ 0)
    (h : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x = y) : IsUnit p := by
  classical
  obtain ⟨a, ha, _⟩ := weightIndex_attained (0 : A →+ ℤ) hp
  have hmono : p = single a (p.coeff a) := by
    ext b
    by_cases he : a = b
    · subst b
      simp
    · have hz : p.coeff b = 0 := by
        by_contra hn
        exact he (h a ha b (Finsupp.mem_support_iff.mpr hn))
      simp [hz, he]
  rw [hmono]
  apply isUnit_of_dvd_one
  refine ⟨single (-a) ((p.coeff a)⁻¹), ?_⟩
  rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ (Finsupp.mem_support_iff.mp ha), one_def]

end Q474.Counter
