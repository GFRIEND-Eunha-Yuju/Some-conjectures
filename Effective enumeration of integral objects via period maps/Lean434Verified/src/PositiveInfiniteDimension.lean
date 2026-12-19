import Mathlib
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Eff.Galois

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem infinite_support (Z : SchFT qbar)
    (h : Set.Infinite {z : Sp qbar ⟶ Z.X | z ≫ Z.π = 𝟙 _}) : Infinite Z.X := by
  refine ⟨fun hfin => h ?_⟩
  have : Finite Z.ratPt := Finite.of_injective _ Z.support_injective
  apply (Set.finite_range (fun x : Z.ratPt => (Z.sectionEquiv x).hom)).subset
  intro z hz
  exact ⟨Z.sectionEquiv.symm ⟨z, hz⟩,
    congrArg SFT.Hom.hom (Z.sectionEquiv.apply_symm_apply ⟨z, hz⟩)⟩

theorem positive_dimension_of_infinite {k : Type} [Field k] (Z : SchFT k)
    [Infinite Z.X] : 0 < topologicalKrullDim Z.X := by
  by_contra! hdim
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  have : Finite Z.X := finite_of_compact_of_discrete
  exact not_finite Z.X

theorem infinite_dimension (Z : SchFT qbar)
    (h : Set.Infinite {z : Sp qbar ⟶ Z.X | z ≫ Z.π = 𝟙 _}) :
    0 < topologicalKrullDim Z.X := by
  have := infinite_support Z h
  exact positive_dimension_of_infinite Z

theorem infinite_dimension_complex (Z : SchFT qbar)
    (h : Set.Infinite {z : Sp qbar ⟶ Z.X | z ≫ Z.π = 𝟙 _})
    (W : SchFT ℂ) (b : W.X ⟶ Z.X) [Surjective b] :
    0 < topologicalKrullDim W.X := by
  have := infinite_support Z h
  have : Infinite W.X := Infinite.of_surjective b b.surjective
  exact positive_dimension_of_infinite W

#print axioms infinite_dimension
#print axioms infinite_dimension_complex
end Positive
