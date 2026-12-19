import ArrowClear

open NumberField Bridge434.Inertia
namespace Q478.External

set_option synthInstance.maxSize 1400
set_option maxHeartbeats 5000000

theorem unramified_away_arrow {K E A : Type} [Field K] [Field E] [Algebra K E]
    [NumberField K] [NumberField E] [IsGalois K E]
    [CommRing A] [Algebra (𝓞 K) A]
    (w : Ideal (𝓞 E)) [w.IsPrime] (hw : w ≠ ⊥)
    (d : 𝓞 K) (hd : algebraMap (𝓞 K) (𝓞 E) d ∉ w)
    {B : Type} [CommRing B] [Algebra (𝓞 K) B] [IsLocalization.Away d B]
    [Algebra B A] [IsScalarTower (𝓞 K) B A] [Module.Finite B A]
    [Algebra.FormallyUnramified B A] (φ : A →ₐ[𝓞 K] E) :
    (w.under (𝓞 (IntermediateField.adjoin K (Set.range φ)))).ramificationIdx (𝓞 K) = 1 := by
  let D := localAlgebra (F := E) (𝓞 E) w
  haveI : IsLocalization w.primeCompl D :=
    localAlgebra_isLocalization (IsFractionRing.injective (𝓞 E) E) w
  haveI : IsLocalRing D := IsLocalization.AtPrime.isLocalRing D w
  haveI : IsIntegrallyClosed D :=
    isIntegrallyClosed_of_isLocalization D w.primeCompl w.primeCompl_le_nonZeroDivisors
  haveI : IsFractionRing D E := IsFractionRing.isFractionRing_of_isLocalization
    w.primeCompl D E w.primeCompl_le_nonZeroDivisors
  haveI : IsIntegrallyClosedIn D E :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn E).mp inferInstance
  haveI : Algebra.Unramified (𝓞 K) B := Algebra.Unramified.of_isLocalization_Away d
  haveI : Algebra.FormallyUnramified (𝓞 K) A := Algebra.FormallyUnramified.comp (𝓞 K) B A
  haveI : Algebra.EssFiniteType (𝓞 K) A := Algebra.EssFiniteType.comp (𝓞 K) B A
  let lift (f : A →ₐ[𝓞 K] E) : A →ₐ[𝓞 K] (D.restrictScalars (𝓞 K)) :=
    f.codRestrict (D.restrictScalars (𝓞 K)) (cleared_arrow_coordinate (B := B) w d hd f)
  apply unramified_coordinate_field w hw
  rintro σ hσ _ ⟨a, rfl⟩
  let g := (σ.toAlgHom.restrictScalars (𝓞 K)).comp φ
  have he : lift g = lift φ := by
    apply arrow_rigidity _ _ (IsLocalRing.residue D)
    intro x
    exact residue_of_translate (D := D) w σ hσ (lift φ x) (lift g x) rfl
  exact congrArg (fun z : D => (z : E)) (DFunLike.congr_fun he a)

#print axioms unramified_away_arrow
end Q478.External



