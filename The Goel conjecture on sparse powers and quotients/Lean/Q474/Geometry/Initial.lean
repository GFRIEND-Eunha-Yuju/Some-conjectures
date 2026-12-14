import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Real support functions and multiplication of Laurent initial forms. -/

namespace Q474.Geometry

open AddMonoidAlgebra

variable {K A : Type*} [Field K] [AddCommGroup A]

noncomputable def weightSlice (w : A →+ ℝ) (r : ℝ) (f : AddMonoidAlgebra K A) :
    AddMonoidAlgebra K A :=
  .ofCoeff (f.coeff.filter fun a => w a = r)

theorem weightSlice_coeff (w : A →+ ℝ) (r : ℝ) (f : AddMonoidAlgebra K A) (a : A) :
    (weightSlice w r f).coeff a = if w a = r then f.coeff a else 0 := rfl

theorem weightSlice_mul (w : A →+ ℝ) {r s : ℝ} {f g : AddMonoidAlgebra K A}
    (hf : ∀ a ∈ f.coeff.support, w a ≤ r) (hg : ∀ b ∈ g.coeff.support, w b ≤ s) :
    weightSlice w (r + s) (f * g) = weightSlice w r f * weightSlice w s g := by
  classical
  ext z
  rw [weightSlice_coeff, coeff_mul_apply_left, coeff_mul_apply_left]
  change (if w z = r + s then
      ∑ a ∈ f.coeff.support, f.coeff a * g.coeff (-a + z) else 0) =
    ∑ a ∈ f.coeff.support with w a = r,
      (weightSlice w r f).coeff a * (weightSlice w s g).coeff (-a + z)
  rw [Finset.sum_filter]
  by_cases hz : w z = r + s
  · rw [ite_eq_left hz]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [weightSlice_coeff, weightSlice_coeff, map_add w, map_neg w]
    by_cases h : w a = r
    · have ht : -w a + w z = s := by rw [h, hz, neg_add_cancel_left]
      simp only [ite_eq_left h, ite_eq_left ht]
    · have hzero : g.coeff (-a + z) = 0 := by
        by_contra hn
        have hb := hg _ (Finsupp.mem_support_iff.mpr hn)
        rw [map_add w, map_neg w] at hb
        exact h (by linarith only [hf a ha, hb, hz])
      simp [h, hzero]
  · rw [ite_eq_right hz]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [weightSlice_coeff, weightSlice_coeff, map_add w, map_neg w]
    by_cases h : w a = r
    · have ht : -w a + w z ≠ s := fun he => hz (by linarith only [he, h])
      simp only [ite_eq_left h, ite_eq_right ht, mul_zero]
    · exact ite_eq_right h

private theorem exists_support_max (w : A →+ ℝ) (f : AddMonoidAlgebra K A) :
    ∃ r : ℝ, (∀ z ∈ f.coeff.support, w z ≤ r) ∧
      (f ≠ 0 → ∃ a ∈ f.coeff.support, w a = r) := by
  by_cases hf : f = 0
  · subst f
    exact ⟨0, by simp, by simp⟩
  have hs : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hf (coeff_eq_zero.mp h))
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image f.coeff.support w hs
  exact ⟨w a, hmax, fun _ => ⟨a, ha, rfl⟩⟩

/-- The support function in a real direction, used only on nonzero polynomials. -/
noncomputable def supportMax (w : A →+ ℝ) (f : AddMonoidAlgebra K A) : ℝ :=
  Classical.choose (exists_support_max w f)

theorem le_supportMax (w : A →+ ℝ) (f : AddMonoidAlgebra K A) :
    ∀ z ∈ f.coeff.support, w z ≤ supportMax w f :=
  (Classical.choose_spec (exists_support_max w f)).1

theorem supportMax_attained (w : A →+ ℝ) {f : AddMonoidAlgebra K A} (hf : f ≠ 0) :
    ∃ a ∈ f.coeff.support, w a = supportMax w f :=
  (Classical.choose_spec (exists_support_max w f)).2 hf

noncomputable def initialForm (w : A →+ ℝ) (f : AddMonoidAlgebra K A) :
    AddMonoidAlgebra K A := weightSlice w (supportMax w f) f

theorem initialForm_ne_zero (w : A →+ ℝ) {f : AddMonoidAlgebra K A} (hf : f ≠ 0) :
    initialForm w f ≠ 0 := by
  obtain ⟨a, ha, he⟩ := supportMax_attained w hf
  intro h
  apply Finsupp.mem_support_iff.mp ha
  simpa [initialForm, weightSlice_coeff, he] using
    congrArg (fun p : AddMonoidAlgebra K A => p.coeff a) h

theorem mem_initialForm_iff (w : A →+ ℝ) (f : AddMonoidAlgebra K A) (a : A) :
    a ∈ (initialForm w f).coeff.support ↔ a ∈ f.coeff.support ∧ w a = supportMax w f := by
  by_cases h : w a = supportMax w f <;>
    simp [Finsupp.mem_support_iff, initialForm, weightSlice_coeff, h]

theorem supportMax_single (w : A →+ ℝ) (a : A) {c : K} (hc : c ≠ 0) :
    supportMax w (single a c) = w a := by
  classical
  have hne : (single a c : AddMonoidAlgebra K A) ≠ 0 := by
    intro h
    apply hc
    simpa using congrArg (fun p : AddMonoidAlgebra K A => p.coeff a) h
  obtain ⟨b, hb, he⟩ := supportMax_attained w hne
  have hab : a = b := by
    by_contra h
    apply Finsupp.mem_support_iff.mp hb
    simp [h]
  exact he.symm.trans (congrArg w hab.symm)

theorem supportMax_one (w : A →+ ℝ) :
    supportMax w (1 : AddMonoidAlgebra K A) = 0 := by
  rw [one_def, supportMax_single w 0 (one_ne_zero : (1 : K) ≠ 0), map_zero]

variable [NoZeroDivisors (AddMonoidAlgebra K A)]

/-- A product cannot lose every coefficient in its highest real weight. -/
theorem supportMax_mul (w : A →+ ℝ) {f g : AddMonoidAlgebra K A}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    supportMax w (f * g) = supportMax w f + supportMax w g := by
  classical
  apply le_antisymm
  · obtain ⟨z, hz, he⟩ := supportMax_attained w (mul_ne_zero hf hg)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hz)
    rw [← he, ← hab, map_add]
    exact add_le_add (le_supportMax w f a ha) (le_supportMax w g b hb)
  · by_contra h
    apply mul_ne_zero (initialForm_ne_zero w hf) (initialForm_ne_zero w hg)
    unfold initialForm
    rw [← weightSlice_mul w (le_supportMax w f) (le_supportMax w g)]
    ext z
    rw [weightSlice_coeff, coeff_zero, Finsupp.zero_apply]
    by_cases hz : w z = supportMax w f + supportMax w g
    · rw [ite_eq_left hz]
      by_contra hne
      exact h (hz ▸ le_supportMax w (f * g) z (Finsupp.mem_support_iff.mpr hne))
    · exact ite_eq_right hz

theorem initialForm_mul (w : A →+ ℝ) (f g : AddMonoidAlgebra K A) :
    initialForm w (f * g) = initialForm w f * initialForm w g := by
  have hzero : initialForm w (0 : AddMonoidAlgebra K A) = 0 := by
    ext z
    simp [initialForm, weightSlice_coeff]
  by_cases hf : f = 0
  · rw [hf, zero_mul, hzero, zero_mul]
  by_cases hg : g = 0
  · rw [hg, mul_zero, hzero, mul_zero]
  unfold initialForm
  rw [supportMax_mul w hf hg]
  exact weightSlice_mul w (le_supportMax w f) (le_supportMax w g)

theorem supportMax_pow (w : A →+ ℝ) {f : AddMonoidAlgebra K A} (hf : f ≠ 0) (n : ℕ) :
    supportMax w (f ^ n) = (n : ℝ) * supportMax w f := by
  induction n with
  | zero => simp [supportMax_one]
  | succ n ih =>
    rw [pow_succ, supportMax_mul w (pow_ne_zero n hf) hf, ih, Nat.cast_succ, add_mul, one_mul]

/-- Real slopes of a factorization, with each factor counted with its multiplicity. -/
theorem supportMax_prod_pow {ι : Type*} (w : A →+ ℝ) (s : Finset ι)
    (f : ι → AddMonoidAlgebra K A) (e : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    supportMax w (∏ i ∈ s, f i ^ e i) = ∑ i ∈ s, (e i : ℝ) * supportMax w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportMax_one]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, f i ^ e i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero (e i) (hfs i hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      supportMax_mul w (pow_ne_zero (e a) hfa) hprod, supportMax_pow w hfa, ih hfs]

end Q474.Geometry
