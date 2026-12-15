import IntEverywhere
import CechHasPlace

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency.types false

variable {K : IntermediateField ℚ ℂ} [NumberField K] {B : Scheme.{0}}
    (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j] (s : List (𝓞 K))
    (h : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) ↔
      (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ Set.range j)

def placeEquivFinPlace : Place j ≃ {v : FinPlace K // ¬ ∀ a ∈ s, a ∈ v.asIdeal} := by
  let g : Place j → {v : FinPlace K // ¬ ∀ a ∈ s, a ∈ v.asIdeal} := fun v =>
    let w : FinPlace K := ⟨(basePrime j v.val).asIdeal, (basePrime j v.val).isPrime, v.property⟩
    ⟨w, (h w).mpr ⟨v.val, rfl⟩⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro v w e
    apply Subtype.ext
    apply j.isOpenEmbedding.injective
    change basePrime j v.val = basePrime j w.val
    apply PrimeSpectrum.ext
    exact congrArg (fun u : FinPlace K => u.asIdeal) (congrArg Subtype.val e)
  · intro v
    obtain ⟨x, hx⟩ := (h v.val).mp v.property
    have he : (basePrime j x).asIdeal = v.val.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hx
    refine ⟨⟨x, he.symm ▸ v.val.ne_bot⟩, ?_⟩
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext he)

@[simp] theorem placeEquivFinPlace_asIdeal (v : Place j) :
    (placeEquivFinPlace j s h v).val.asIdeal = (basePrime j v.val).asIdeal := rfl

@[simp] theorem placeEquivFinPlace_symm_asIdeal
    (v : {w : FinPlace K // ¬ ∀ a ∈ s, a ∈ w.asIdeal}) :
    (basePrime j ((placeEquivFinPlace j s h).symm v).val).asIdeal = v.val.asIdeal := by
  rw [← placeEquivFinPlace_asIdeal j s h, Equiv.apply_symm_apply]

#print axioms placeEquivFinPlace
end
end Bridge434.Cech
