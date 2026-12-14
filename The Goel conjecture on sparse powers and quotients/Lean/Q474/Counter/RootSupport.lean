import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Fintype.Card

/-! Support of the Laurent form on a residue class after taking a common power. -/

namespace Q474.Counter

variable {K Γ ι : Type*} [Field K]

/-- Distinct characteristic roots remain distinct in the exponent group
    when their images under a character are distinct positive powers. -/
theorem root_injective [CommGroup Γ] {g : ι → Γ} (χ : Γ →* Kˣ) (b : ι → Kˣ) {w : ℕ}
    (hw : 0 < w) (hχ : ∀ i, χ (g i) = b i ^ w)
    (hnd : ∀ i j, i ≠ j → ∀ n : ℕ, 0 < n → b i ^ n ≠ b j ^ n) :
    Function.Injective g := by
  intro i j h
  by_contra hne
  apply hnd i j hne w hw
  rw [← hχ i, ← hχ j, h]

variable [Fintype ι]

noncomputable def rootForm (g : ι → Γ) (c : ι → K) :
    AddMonoidAlgebra K (Additive Γ) :=
  ∑ i, AddMonoidAlgebra.single (Additive.ofMul (g i)) (c i)

variable {g : ι → Γ} {c : ι → K}

theorem rootForm_coeff (hg : Function.Injective g) (c : ι → K) (i : ι) :
    (rootForm g c).coeff (Additive.ofMul (g i)) = c i := by
  classical
  rw [rootForm, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro j _ hji
    rw [AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne' (fun he => hji (hg (Additive.ofMul.injective he)))

theorem mem_rootForm_support (hg : Function.Injective g) (hc : ∀ i, c i ≠ 0)
    {x : Additive Γ} :
    x ∈ (rootForm g c).coeff.support ↔ ∃ i, Additive.ofMul (g i) = x := by
  rw [Finsupp.mem_support_iff]
  constructor
  · intro hx
    by_contra h
    apply hx
    rw [rootForm, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne' (fun he => h ⟨i, he⟩)
  · rintro ⟨i, rfl⟩
    rw [rootForm_coeff hg]
    exact hc i

theorem rootForm_card (hg : Function.Injective g) (hc : ∀ i, c i ≠ 0) :
    (rootForm g c).coeff.support.card = Fintype.card ι := by
  classical
  have hs : (rootForm g c).coeff.support =
      Finset.univ.image (fun i => Additive.ofMul (g i)) := by
    ext x
    simp only [mem_rootForm_support hg hc, Finset.mem_image, Finset.mem_univ, true_and]
  have hinj : Function.Injective (fun i => Additive.ofMul (g i)) :=
    fun _ _ h => hg (Additive.ofMul.injective h)
  rw [hs, Finset.card_image_of_injective _ hinj, Finset.card_univ]

end Q474.Counter
