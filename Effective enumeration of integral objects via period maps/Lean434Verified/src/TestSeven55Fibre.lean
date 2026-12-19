import TestSeven55Sections

noncomputable section
namespace Q478.TheoremSeven.Seven55
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Cone.QuotientModel
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44 Seven53
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Branch.Surface.Sections

/-! # The base change in the two lower bounds is the original complex fibre -/

abbrev atComplex : Sp ℂ ⟶ base := Sp.map embedding ≫ presentation.generic

variable {X : Scheme.{0}} (p : X ⟶ Sp Ground)

theorem comparison_square : IsPullback (pullback.fst Seven53.complexPoint p)
    (pullback.snd Seven53.complexPoint p) atComplex (overOpen p) := by
  apply (IsPullback.of_hasPullback Seven53.complexPoint p).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) baseIso
  · simp
  · simp
  · simpa only [Iso.refl_hom,Category.id_comp] using complex_square
  · simp [overOpen]

def comparison : pullback Seven53.complexPoint p ≅ pullback atComplex (overOpen p) :=
  (comparison_square p).isoPullback

/-- Both projections, including the projection to the arithmetic scheme, are fixed. -/
theorem comparison_over :
    (comparison p).hom ≫ pullback.fst atComplex (overOpen p) = pullback.fst Seven53.complexPoint p ∧
    (comparison p).hom ≫ pullback.snd atComplex (overOpen p) = pullback.snd Seven53.complexPoint p :=
  ⟨(comparison_square p).isoPullback_hom_fst,(comparison_square p).isoPullback_hom_snd⟩

abbrev surfaceD := identityAtlas surfaceP
abbrev coneD := identityAtlas coneP

instance surface_affine : IsAffine surfaceD.U := open_presentations.1.2.1
instance cone_affine : IsAffine coneD.U := open_presentations.2.2.1
instance surface_ft : LocallyOfFiniteType surfaceD.p := open_presentations.1.2.2.1
instance cone_ft : LocallyOfFiniteType coneD.p := open_presentations.2.2.2.1

def surfaceOpenJ : ComplexAtlas (R₀ surfaceD atComplex) := by
  letI := affine_sft surfaceD atComplex
  exact J₀ surfaceD atComplex

def coneOpenJ : ComplexAtlas (R₀ coneD atComplex) := by
  letI := affine_sft coneD atComplex
  exact J₀ coneD atComplex

def surfaceCompare : surfaceJ.obj.X ≅ surfaceOpenJ.obj.X := comparison surfaceProjection
def coneCompare : coneJ.obj.X ≅ coneOpenJ.obj.X := comparison coneProjection

theorem surface_compat : surfaceCompare.hom ≫ surfaceOpenJ.obj.π = surfaceJ.obj.π ∧
    surfaceCompare.hom ≫ uMap surfaceD atComplex = uMap surfaceAtlas Seven53.complexPoint :=
  comparison_over surfaceProjection

theorem cone_compat : coneCompare.hom ≫ coneOpenJ.obj.π = coneJ.obj.π ∧
    coneCompare.hom ≫ uMap coneD atComplex = uMap coneAtlas Seven53.complexPoint :=
  comparison_over coneProjection

private theorem dim_eq {Y Z : Scheme.{0}} (e : Y ≅ Z) : topologicalKrullDim Z = topologicalKrullDim Y :=
  (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm

theorem open_dimensions : topologicalKrullDim (R₀ surfaceD atComplex).U = 2 ∧
    topologicalKrullDim (R₀ coneD atComplex).U = 3 ∧ nnNormal (R₀ coneD atComplex).U :=
  ⟨(dim_eq surfaceCompare).trans atlas_dimensions.1,
   (dim_eq coneCompare).trans atlas_dimensions.2.1,
   nnNormal_of_open coneCompare.inv atlas_dimensions.2.2⟩

end Q478.TheoremSeven.Seven55
end
