import Q474.Counter.Binomial
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.GroupWithZero.Hom

/-! Multiplication of initial forms and the simple factor detected by an exposed pair. -/

namespace Q474.Counter

open AddMonoidAlgebra

variable {K A : Type*} [Field K] [AddCommGroup A]

noncomputable def weightPart (w : A →+ ℤ) (n : ℤ) (f : AddMonoidAlgebra K A) :
    AddMonoidAlgebra K A :=
  .ofCoeff (f.coeff.filter fun a => w a = n)

theorem weightPart_coeff (w : A →+ ℤ) (n : ℤ) (f : AddMonoidAlgebra K A) (a : A) :
    (weightPart w n f).coeff a = if w a = n then f.coeff a else 0 := rfl

@[simp] theorem weightPart_zero (w : A →+ ℤ) (n : ℤ) :
    weightPart w n (0 : AddMonoidAlgebra K A) = 0 := by
  ext z
  simp [weightPart_coeff]

theorem weightPart_mul (w : A →+ ℤ) {r s : ℤ} {f g : AddMonoidAlgebra K A}
    (hf : ∀ a ∈ f.coeff.support, w a ≤ r) (hg : ∀ b ∈ g.coeff.support, w b ≤ s) :
    weightPart w (r + s) (f * g) = weightPart w r f * weightPart w s g := by
  classical
  ext z
  rw [weightPart_coeff, coeff_mul_apply_left, coeff_mul_apply_left]
  change (if w z = r + s then
      ∑ a ∈ f.coeff.support, f.coeff a * g.coeff (-a + z) else 0) =
    ∑ a ∈ f.coeff.support with w a = r,
      (weightPart w r f).coeff a * (weightPart w s g).coeff (-a + z)
  rw [Finset.sum_filter]
  by_cases hz : w z = r + s
  · rw [ite_eq_left hz]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have hle := hf a ha
    rw [weightPart_coeff, weightPart_coeff, map_add w, map_neg w]
    by_cases h : w a = r
    · have ht : -w a + w z = s := by omega
      simp only [ite_eq_left h, ite_eq_left ht]
    · have hzero : g.coeff (-a + z) = 0 := by
        by_contra hn
        have hb := hg _ (Finsupp.mem_support_iff.mpr hn)
        rw [map_add, map_neg] at hb
        omega
      simp [h, hzero]
  · rw [ite_eq_right hz]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [weightPart_coeff, weightPart_coeff, map_add w, map_neg w]
    by_cases h : w a = r
    · have ht : -w a + w z ≠ s := by omega
      simp only [ite_eq_left h, ite_eq_right ht, mul_zero]
    · exact ite_eq_right h

theorem weightBound_mul (w : A →+ ℤ) {r s : ℤ} {f g : AddMonoidAlgebra K A}
    (hf : ∀ a ∈ f.coeff.support, w a ≤ r) (hg : ∀ b ∈ g.coeff.support, w b ≤ s) :
    ∀ z ∈ (f * g).coeff.support, w z ≤ r + s := by
  intro z hz
  by_contra h
  apply (Finsupp.mem_support_iff.mp hz)
  rw [coeff_mul_apply_left]
  change ∑ a ∈ f.coeff.support, f.coeff a * g.coeff (-a + z) = 0
  apply Finset.sum_eq_zero
  intro a ha
  have hle := hf a ha
  have hzero : g.coeff (-a + z) = 0 := by
    by_contra hn
    have hb := hg _ (Finsupp.mem_support_iff.mpr hn)
    rw [map_add, map_neg] at hb
    omega
  rw [hzero, mul_zero]

private theorem exists_weight_bound (w : A →+ ℤ) (f : AddMonoidAlgebra K A) :
    ∃ n : ℤ, (∀ z ∈ f.coeff.support, w z ≤ n) ∧
      (f ≠ 0 → ∃ a ∈ f.coeff.support, w a = n) := by
  by_cases hf : f = 0
  · subst f
    exact ⟨0, by simp, by simp⟩
  have hs : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hf (coeff_eq_zero.mp h))
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image f.coeff.support w hs
  exact ⟨w a, hmax, fun _ => ⟨a, ha, rfl⟩⟩

noncomputable def weightIndex (w : A →+ ℤ) (f : AddMonoidAlgebra K A) : ℤ :=
  Classical.choose (exists_weight_bound w f)

theorem le_weightIndex (w : A →+ ℤ) (f : AddMonoidAlgebra K A) :
    ∀ z ∈ f.coeff.support, w z ≤ weightIndex w f :=
  (Classical.choose_spec (exists_weight_bound w f)).1

theorem weightIndex_attained (w : A →+ ℤ) {f : AddMonoidAlgebra K A} (hf : f ≠ 0) :
    ∃ a ∈ f.coeff.support, w a = weightIndex w f :=
  (Classical.choose_spec (exists_weight_bound w f)).2 hf

theorem weightPart_index_ne_zero (w : A →+ ℤ) {f : AddMonoidAlgebra K A} (hf : f ≠ 0) :
    weightPart w (weightIndex w f) f ≠ 0 := by
  obtain ⟨a, ha, he⟩ := weightIndex_attained w hf
  intro h
  apply Finsupp.mem_support_iff.mp ha
  simpa [weightPart_coeff, he] using congrArg (fun p : AddMonoidAlgebra K A => p.coeff a) h

theorem weightIndex_eq (w : A →+ ℤ) {f : AddMonoidAlgebra K A} {n : ℤ}
    (hb : ∀ z ∈ f.coeff.support, w z ≤ n) (h : weightPart w n f ≠ 0) :
    weightIndex w f = n := by
  have hf : f ≠ 0 := fun he => h (by rw [he, weightPart_zero])
  obtain ⟨a, ha, he⟩ := weightIndex_attained w hf
  apply le_antisymm (he ▸ hb a ha : weightIndex w f ≤ n)
  by_contra hn
  apply h
  ext z
  rw [weightPart_coeff, coeff_zero, Finsupp.zero_apply]
  by_cases hz : w z = n
  · rw [ite_eq_left hz]
    by_contra hne
    have hle := le_weightIndex w f z (Finsupp.mem_support_iff.mpr hne)
    rw [hz] at hle
    exact hn hle
  · exact ite_eq_right hz

variable [NoZeroDivisors (AddMonoidAlgebra K A)]

theorem weightIndex_mul (w : A →+ ℤ) {f g : AddMonoidAlgebra K A}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    weightIndex w (f * g) = weightIndex w f + weightIndex w g := by
  apply weightIndex_eq w (weightBound_mul w (le_weightIndex w f) (le_weightIndex w g))
  rw [weightPart_mul w (le_weightIndex w f) (le_weightIndex w g)]
  exact mul_ne_zero (weightPart_index_ne_zero w hf) (weightPart_index_ne_zero w hg)

/-- The highest weight form is multiplicative even when several exponents tie. -/
noncomputable def weightInitial (w : A →+ ℤ) :
    AddMonoidAlgebra K A →*₀ AddMonoidAlgebra K A where
  toFun f := weightPart w (weightIndex w f) f
  map_zero' := weightPart_zero w _
  map_one' := by
    have he : weightPart w 0 (1 : AddMonoidAlgebra K A) = 1 := by
      classical
      ext z
      by_cases hz : z = 0
      · subst z; simp [weightPart_coeff]
      · simp [weightPart_coeff, one_def, Ne.symm hz]
    have hb : ∀ z ∈ (1 : AddMonoidAlgebra K A).coeff.support, w z ≤ 0 := by
      intro z hz
      have hz' := Finsupp.mem_support_iff.mp hz
      by_cases h : z = 0
      · simp [h]
      · classical
        simp [one_def, Ne.symm h] at hz'
    rw [weightIndex_eq w hb (by rw [he]; exact one_ne_zero)]
    exact he
  map_mul' f g := by
    by_cases hf : f = 0
    · subst f; simp only [zero_mul, weightPart_zero]
    by_cases hg : g = 0
    · subst g; simp only [mul_zero, weightPart_zero]
    rw [weightIndex_mul w hf hg]
    exact weightPart_mul w (le_weightIndex w f) (le_weightIndex w g)

theorem mem_weightInitial (w : A →+ ℤ) {p : AddMonoidAlgebra K A} {a : A}
    (ha : a ∈ p.coeff.support) (he : w a = weightIndex w p) :
    a ∈ (weightInitial w p).coeff.support := by
  change a ∈ (weightPart w (weightIndex w p) p).coeff.support
  rw [Finsupp.mem_support_iff, weightPart_coeff, ite_eq_left he]
  exact Finsupp.mem_support_iff.mp ha

theorem weightInitial_exposed_pair (f : AddMonoidAlgebra K A) (w : A →+ ℤ)
    {x y : A} (hx : x ∈ f.coeff.support) (_hy : y ∈ f.coeff.support)
    (hxy : x ≠ y) (hw : w x = w y)
    (hmax : ∀ z ∈ f.coeff.support, z ≠ x → z ≠ y → w z < w x) :
    weightInitial w f = single x (f.coeff x) + single y (f.coeff y) := by
  classical
  have hb : ∀ z ∈ f.coeff.support, w z ≤ w x := by
    intro z hz
    by_cases h : z = x
    · exact le_of_eq (congrArg w h)
    by_cases h' : z = y
    · exact le_of_eq ((congrArg w h').trans hw.symm)
    exact (hmax z hz h h').le
  have hn : weightPart w (w x) f ≠ 0 := by
    intro he
    apply Finsupp.mem_support_iff.mp hx
    simpa [weightPart_coeff] using
      congrArg (fun p : AddMonoidAlgebra K A => p.coeff x) he
  change weightPart w (weightIndex w f) f = _
  rw [weightIndex_eq w hb hn]
  ext z
  by_cases hz : z = x
  · subst z
    simp [weightPart_coeff, Ne.symm hxy]
  by_cases hz' : z = y
  · subst z
    simp [weightPart_coeff, hxy, hw]
  by_cases h : f.coeff z = 0
  · simp [weightPart_coeff, Ne.symm hz, Ne.symm hz', h]
  have hne := (hmax z (Finsupp.mem_support_iff.mpr h) hz hz').ne
  simp [weightPart_coeff, Ne.symm hz, Ne.symm hz', hne]

theorem simple_factor_of_squarefree_image {R S : Type*} [CommMonoidWithZero R]
    [CommMonoidWithZero S] [Nontrivial S] [WfDvdMonoid R] (φ : R →*₀ S)
    (f : R) (hs : Squarefree (φ f)) (hn : ¬ IsUnit (φ f)) :
    ∃ p, Irreducible p ∧ p ∣ f ∧ ¬ p ^ 2 ∣ f := by
  have hex : ∀ a : R, a ≠ 0 → ¬ IsUnit (φ a) →
      ∃ p, Irreducible p ∧ p ∣ a ∧ ¬ IsUnit (φ p) := by
    intro a
    induction a using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun h => (h rfl).elim
    | unit u hu => exact fun _ h => (h (hu.map φ)).elim
    | mul a p ha hp ih =>
      intro _ h
      by_cases hunit : IsUnit (φ p)
      · have h' : ¬ IsUnit (φ a) := by
          intro hu
          apply h
          rw [map_mul]
          exact hunit.mul hu
        obtain ⟨q, hq, hdiv, hnon⟩ := ih ha h'
        exact ⟨q, hq, dvd_mul_of_dvd_right hdiv p, hnon⟩
      · exact ⟨p, hp, dvd_mul_right p a, hunit⟩
  have hf : f ≠ 0 := fun he => hs.ne_zero (by rw [he, map_zero])
  obtain ⟨p, hp, hdiv, hnon⟩ := hex f hf hn
  refine ⟨p, hp, hdiv, ?_⟩
  rintro ⟨q, he⟩
  apply hnon
  apply hs
  exact ⟨φ q, by rw [he, pow_two, map_mul, map_mul]⟩

theorem exposed_pair_has_simple_factor [CharZero K] [WfDvdMonoid (AddMonoidAlgebra K A)]
    (f : AddMonoidAlgebra K A) (w v : A →+ ℤ)
    {x y : A} (hx : x ∈ f.coeff.support) (hy : y ∈ f.coeff.support)
    (hv : v x ≠ v y) (hw : w x = w y)
    (hmax : ∀ z ∈ f.coeff.support, z ≠ x → z ≠ y → w z < w x) :
    ∃ p, Irreducible p ∧ p ∣ f ∧ ¬ p ^ 2 ∣ f := by
  apply simple_factor_of_squarefree_image (weightInitial w) f
  · rw [weightInitial_exposed_pair f w hx hy (fun h => hv (congrArg v h)) hw hmax]
    exact binomial_squarefree v hv (Finsupp.mem_support_iff.mp hx) (Finsupp.mem_support_iff.mp hy)
  · rw [weightInitial_exposed_pair f w hx hy (fun h => hv (congrArg v h)) hw hmax]
    exact binomial_not_isUnit v hv (Finsupp.mem_support_iff.mp hx) (Finsupp.mem_support_iff.mp hy)

end Q474.Counter
