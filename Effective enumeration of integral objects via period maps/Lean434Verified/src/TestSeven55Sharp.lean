import TestSeven55Period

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
open Positive.Output.AtlasYoneda

/-! # Specializations of both actual lower bounds with no new premises
The arguments below do not derive the lower bounds from the known dimensions.
The matching upper bounds are kept separate. -/

theorem surface_classes :
    Infinite (Skeleton (restrictStack (points surfaceP) presentation.generic).EssImageSubcategory) :=
  open_presentations.1.2.2.2.2.2.2

theorem cone_classes :
    Infinite (Skeleton (restrictStack (points coneP) presentation.generic).EssImageSubcategory) :=
  open_presentations.2.2.2.2.2.2.2

/-- The exact inputs consumed by the two theorems. In particular `J₀` is not
an independently chosen complex atlas. -/
theorem bound_inputs :
    letI := affine_sft surfaceD (Sp.map embedding ≫ presentation.generic)
    letI := affine_sft coneD (Sp.map embedding ≫ presentation.generic)
    (Nonempty (Tests (points surfaceP) surfaceD) ∧
      SevenPeriod (J₀ surfaceD (Sp.map embedding ≫ presentation.generic)) ∧
      Infinite (Skeleton (restrictStack (points surfaceP) presentation.generic).EssImageSubcategory)) ∧
    (Nonempty (Tests (points coneP) coneD) ∧
      nnNormal (R₀ coneD (Sp.map embedding ≫ presentation.generic)).U ∧
      SevenPeriod (J₀ coneD (Sp.map embedding ≫ presentation.generic)) ∧
      Infinite (Skeleton (restrictStack (points coneP) presentation.generic).EssImageSubcategory)) :=
  ⟨⟨⟨identityTests surfaceP⟩, surface_period, surface_classes⟩,
    ⟨identityTests coneP⟩, open_dimensions.2.2, cone_period, cone_classes⟩

/-- Apply the actual universal theorems at the rational subfield, the two
prime ideals and their rows. Neither equality of dimensions is an input. -/
theorem specialize_lower_bounds :
    2 ≤ topologicalKrullDim (R₀ surfaceD (Sp.map embedding ≫ presentation.generic)).U ∧
    3 ≤ topologicalKrullDim (R₀ coneD (Sp.map embedding ≫ presentation.generic)).U := by
  constructor
  · exact reduced_lower_bound K₀ rows excluded presentation surfaceD (points surfaceP)
      (identityTests surfaceP) embedding surface_period surface_classes
  · exact normal_lower_bound K₀ rows excluded presentation coneD (points coneP)
      (identityTests coneP) embedding open_dimensions.2.2 cone_period cone_classes

/-- Sharpness on exactly these instances; the opposite inequalities use the
computations on the original complex schemes, via the two pullback isomorphisms. -/
theorem sharp_on_place_open :
    (PresentedInfinite surfaceP presentation.generic ∧ SevenPeriod surfaceOpenJ ∧
      topologicalKrullDim (R₀ surfaceD (Sp.map embedding ≫ presentation.generic)).U = 2) ∧
    (PresentedInfinite coneP presentation.generic ∧ SevenPeriod coneOpenJ ∧
      nnNormal (R₀ coneD (Sp.map embedding ≫ presentation.generic)).U ∧
      topologicalKrullDim (R₀ coneD (Sp.map embedding ≫ presentation.generic)).U = 3) :=
  ⟨⟨open_presentations.1, surface_period, le_antisymm open_dimensions.1.le specialize_lower_bounds.1⟩,
   open_presentations.2, cone_period, open_dimensions.2.2,
     le_antisymm open_dimensions.2.1.le specialize_lower_bounds.2⟩

end Q478.TheoremSeven.Seven55
end
