import Q473.Main.OrderTheorem
import Q473.Main.ColemanBounds

import Q473.DepthBridge.NaturalFamilies

open AlgebraicGeometry CategoryTheory
namespace Q473.Main
open Q473.PolarBridge Q473.Variety Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge

/-- Every geometric endomorphism ring occurs as an actual ground
endomorphism ring within the enlarged degree bound. -/
theorem geometric_as_ground (actions : IntegralProductActions)
    {n d : ℕ} (i : FixedDimension n d) :
    ∃ j : ProductEntry n ((d * 3 ^ ((2*n)^4))),
      Nonempty (↥(geometricEndRing i.val.variety) ≃+* j.variety.NaturalEnd) := by
  obtain ⟨f, hf⟩ := actions i.val.variety
  obtain ⟨F, hfin, _, hdeg, hfix⟩ :=
    geometric_end_field_bound i.val.variety f hf (by simp)
  have hd : Module.finrank ℚ F ≤ (d * 3 ^ ((2*n)^4)) := by
    rw [← Module.finrank_mul_finrank ℚ i.val.K F]
    rw [i.property] at hdeg
    exact Nat.mul_le_mul i.val.degree hdeg
  have he : fixedEndRing i.val.variety F = geometricEndRing i.val.variety := by
    apply SetLike.ext
    intro r
    exact ⟨fun h => h.1, fun h => ⟨h, fun σ hσ => hfix σ hσ ⟨r, h⟩⟩⟩
  let : NumberField F := NumberField.of_module_finite i.val.K F
  have hi : IsIntegralHom (baseSpecMap F) := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap i.val.K F)))
    apply IsIntegralHom.SpecMap_iff.mpr
    change (algebraMap i.val.K F).IsIntegral
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hs : Surjective (baseSpecMap F) := by
    refine ⟨fun y => ⟨(show PrimeSpectrum F from ⟨⊥, inferInstance⟩), ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum i.val.K) _ _
  obtain ⟨B, dim⟩ :=
    @exists_integral_pullback i.val.K ↥F _ _ i.val.variety (baseSpecMap F) hi hs
  refine ⟨⟨↥F, B.variety, (dim.trans i.property).le, hd⟩, ?_⟩
  rw [← he]
  exact ⟨(naturalFieldRingEquiv F B).symm⟩

theorem geometric_of_ground_coleman (actions : IntegralProductActions)
    (ground : NaturalColeman) : NaturalGeometricColeman := by
  classical
  apply naturalGeometricColeman_of_geometric
  intro n d _
  choose j iso using fun i : FixedDimension n d => geometric_as_ground actions i
  obtain ⟨s, hs, cover⟩ := ground n ((d * 3 ^ ((2*n)^4)))
  choose label mem equiv using fun i => cover (j i)
  have fin : (label '' Set.univ).Finite := hs.subset (by
    rintro _ ⟨i, _, rfl⟩
    exact mem i)
  obtain ⟨t, _, ht, eq⟩ := fin.exists_subset_finite_image_eq
    (f := label) (s := Set.univ) (Set.Subset.refl _)
  refine ⟨t, ht, fun i => ?_⟩
  have hi : label i ∈ label '' t := by
    rw [eq]
    exact ⟨i, Set.mem_univ i, rfl⟩
  obtain ⟨l, hl, e⟩ := hi
  have h := equiv l
  rw [e] at h
  exact ⟨l, hl, ⟨(((iso i).some.trans (equiv i).some).trans h.some.symm).trans
    (iso l).some.symm⟩⟩

end Q473.Main
