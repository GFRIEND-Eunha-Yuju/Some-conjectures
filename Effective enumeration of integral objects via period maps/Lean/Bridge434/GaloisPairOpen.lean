import CechOpenPlace
import IntegralFraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open OAI.NumberTheory.Transcendence
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem generic_open_properties {R K : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    (V : (Spec (CommRingCat.of R)).Opens) (f : Spec (CommRingCat.of K) ⟶ V.toScheme)
    (e : f ≫ V.ι = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    IntegralLLP f ∧ QuasiCompact f ∧ QuasiSeparated f := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hg : IntegralLLP g := fraction_llp R K
  let i := pullback.lift (𝟙 (Spec (CommRingCat.of K))) f
    (show 𝟙 _ ≫ g = f ≫ V.ι by rw [Category.id_comp]; exact e.symm)
  have hi : i ≫ pullback.fst g V.ι = 𝟙 _ := pullback.lift_fst ..
  haveI : IsIso i := by
    refine ⟨⟨pullback.fst g V.ι, hi, ?_⟩⟩
    apply (cancel_mono (pullback.fst g V.ι)).mp
    rw [Category.assoc, hi, Category.comp_id, Category.id_comp]
  have h : i ≫ pullback.snd g V.ι = f := pullback.lift_snd ..
  rw [← h]
  exact ⟨(IntegralLLP.of_isIso i).comp (hg.pullback_snd V.ι), inferInstance, inferInstance⟩

theorem placeOpen_generic (K : IntermediateField ℚ ℂ) [NumberField K]
    (s : List (𝓞 K)) (hs : ∃ a ∈ s, a ≠ 0) :
    ∃ f : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme,
      f ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) ∧
      IntegralLLP f ∧ QuasiCompact f ∧ QuasiSeparated f := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))
  have hr : Set.range g ⊆ Set.range (placeOpen K s).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, hn⟩ := hs
    change PrimeSpectrum.comap (algebraMap (𝓞 K) K) x ∉
      PrimeSpectrum.zeroLocus {z : 𝓞 K | z ∈ s}
    rw [PrimeSpectrum.mem_zeroLocus]
    intro h
    have hm : algebraMap (𝓞 K) K a ∈ (x : PrimeSpectrum K).asIdeal :=
      h (show a ∈ {z : 𝓞 K | z ∈ s} from ha)
    have hx : (x : PrimeSpectrum K) = ⟨⊥, inferInstance⟩ := Subsingleton.elim _ _
    rw [hx] at hm
    apply hn
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_zero]
    exact Ideal.mem_bot.mp hm
  let f := IsOpenImmersion.lift (placeOpen K s).ι g hr
  have e : f ≫ (placeOpen K s).ι = g := IsOpenImmersion.lift_fac _ _ _
  exact ⟨f, e, generic_open_properties _ f e⟩

#print axioms placeOpen_generic
end
end Bridge434.Cech
