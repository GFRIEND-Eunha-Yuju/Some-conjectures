import Q474.Counter.ProductSupport
import Q474.Counter.ExpandingBound
import Q474.Counter.PatchCut
import Q474.Arithmetic.ExpansionCut

namespace Q474.Arithmetic
open Q474.Geometry Q474.Counter OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField
noncomputable section
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {n : ℕ}
local notation "A" => AddMonoidAlgebra K (Option ι → ℤ)

theorem expansion_support (f : (Option ι → ℤ) → ℝ) (hf : ∀ a b, f (a + b) = f a + f b)
    (p : Fin n → A) (w : Fin n → ℝ)
    (hp : ∀ i, ∀ a ∈ (p i).coeff.support, f a ≤ w i)
    (s : Finset (Fin n)) (d : Fin n → ℕ) :
    ∀ u ∈ (∏ i ∈ s, p i ^ d i).coeff.support, f u ≤ ∑ i ∈ s, (d i : ℝ) * w i := by
  have one : ∀ u ∈ (1 : A).coeff.support, f u ≤ 0 := by
    intro u hu
    have h : u = 0 := by
      by_contra hn
      apply Finsupp.mem_support_iff.mp hu
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_right (Ne.symm hn)]
    have he := hf 0 0
    rw [zero_add] at he
    rw [h]
    linarith
  have pow (i : Fin n) (k : ℕ) : ∀ u ∈ (p i ^ k).coeff.support, f u ≤ (k : ℝ) * w i := by
    induction k with
    | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact one
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
      intro u hu
      obtain ⟨a,ha,b,hb,rfl⟩ := support_decompose _ _ hu
      rw [hf]
      exact add_le_add (ih a ha) (hp i b hb)
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    intro u hu
    obtain ⟨a,ha,b,hb,rfl⟩ := support_decompose _ _ hu
    rw [hf]
    exact add_le_add (pow i _ a ha) (ih b hb)

variable [NumberField K] [NumberField L]

def expansionTerm (e : K ≃+* L) (g : ι → K) (m : ℕ) (u : Option ι → ℤ) : L :=
  (m : L) ^ u none * e (∏ j, g j ^ u (some j)) ^ m

theorem expansionTerm_ne (e : K ≃+* L) (g : ι → K) (hg : ∀ j, g j ≠ 0)
    {m : ℕ} (hm : 0 < m) (u : Option ι → ℤ) : expansionTerm e g m u ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne'))
    (pow_ne_zero _ ((map_ne_zero_iff _ e.injective).mpr
      (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hg j))))

theorem expansionTerm_add (e : K ≃+* L) (g : ι → K) (hg : ∀ j, g j ≠ 0)
    {m : ℕ} (hm : 0 < m) (u v : Option ι → ℤ) :
    expansionTerm e g m (u + v) = expansionTerm e g m u * expansionTerm e g m v := by
  have h : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [expansionTerm,Pi.add_apply,zpow_add₀ h,zpow_add₀ (hg _),
    Finset.prod_mul_distrib,map_mul,mul_pow]
  ring

theorem expansionTerm_single (e : K ≃+* L) (g : ι → K) (hg : ∀ j, g j ≠ 0)
    {m : ℕ} (hm : 0 < m) (u : Option ι → ℤ) (c : K) :
    e (torusEvaluation (orbitTuple g hg m) (AddMonoidAlgebra.single u c)) =
      e c * expansionTerm e g m u := by
  rw [torusEvaluation_single,Fintype.prod_option]
  have he : (∏ j, (orbitTuple g hg m (some j) : K) ^ u (some j)) =
      (∏ j, g j ^ u (some j)) ^ m := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (g j ^ m) ^ u (some j) = _
    rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]
  rw [he,expansionTerm]
  simp [orbitTuple,hm]

end
end Q474.Arithmetic
