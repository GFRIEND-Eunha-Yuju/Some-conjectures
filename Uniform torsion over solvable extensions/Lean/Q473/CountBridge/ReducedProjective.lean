import Mathlib

/-! Identifying reduced closed subschemes by their underlying closed sets. -/

open AlgebraicGeometry CategoryTheory
namespace Q473.CountBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

/-- Each homogeneous local ring embeds in an ordinary localization. -/
theorem reducedProj {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] [_root_.IsReduced A] :
    AlgebraicGeometry.IsReduced (Proj 𝒜) := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro p
  have : _root_.IsReduced (CommRingCat.of
      (HomogeneousLocalization.AtPrime 𝒜 p.asHomogeneousIdeal.toIdeal)) := by
    exact isReduced_of_injective
      (algebraMap (HomogeneousLocalization.AtPrime 𝒜 p.asHomogeneousIdeal.toIdeal)
        (Localization p.asHomogeneousIdeal.toIdeal.primeCompl))
      (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (Proj.stalkIso 𝒜 p).hom.hom
    (Proj.stalkIso 𝒜 p).commRingCatIsoToRingEquiv.injective

variable {X Y Z : Scheme.{0}}

/-- On each affine open the kernel has reduced quotient because it embeds
in the sections of the reduced source. -/
private theorem kernel_reduced_source [AlgebraicGeometry.IsReduced X]
    (f : X ⟶ Z) [QuasiCompact f] :
    Scheme.IdealSheafData.vanishingIdeal f.ker.support = f.ker := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  ext U : 2
  simp only [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply,
    RingHom.ker_eq_comap_bot]
  exact Ideal.radical_eq_iff.mpr (Ideal.isRadical_bot.comap _)

/-- An isomorphism over the ambient scheme for reduced closed immersions
whose images have the same closure. -/
theorem reduced_closed_iso [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced Y]
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (h : closure (Set.range i) = closure (Set.range j)) :
    ∃ e : X ≅ Y, e.hom ≫ j = i := by
  have hs : i.ker.support = j.ker.support := by
    apply SetLike.coe_injective
    rw [i.support_ker, j.support_ker, h]
  have hk : j.ker = i.ker := by
    rw [← kernel_reduced_source j, ← kernel_reduced_source i, hs]
  have := IsClosedImmersion.isIso_lift j i hk
  exact ⟨asIso (IsClosedImmersion.lift j i hk.le), IsClosedImmersion.lift_fac j i hk.le⟩

/-- The closure of the image of an irreducible scheme is determined by
the image of its generic point. -/
theorem closure_range_generic [IrreducibleSpace X] (i : X ⟶ Z) :
    closure (Set.range i) = closure ({i (genericPoint X)} : Set Z) := by
  simpa only [Set.image_univ] using ((genericPoint_spec X).image i.continuous).def.symm

end Q473.CountBridge
