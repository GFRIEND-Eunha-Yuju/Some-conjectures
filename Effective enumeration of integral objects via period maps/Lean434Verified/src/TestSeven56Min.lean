import TestSeven55Geometry

noncomputable section
namespace Q478.TheoremSeven.Seven56
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44
open Seven53 Seven54 Seven55
open scoped Classical TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Positive.Output Positive.Output.AtlasYoneda PlaceRaw PlaceDecode PlaceDecodeSearch
open PlaceCodes PlacePresentation PlaceCount PlaceNormalize PlaceSyntax PlaceDeep
universe u v w

/-! Dimensions of bases with infinitely many distinct generic classes. The
lower bounds do not require an obstruction to lifting. The two witnesses
attain these bounds even with that further requirement (see `TestSeven56`). -/
inductive Realized (P : Scheme.{0} → Prop) : WithBot ℕ∞ → Prop where
  | atPlace (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
      [IsAffine D.U] [LocallyOfFiniteType D.p]
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (ρ : K →+* ℂ)
      (hp : P (R₀ D (Sp.map ρ ≫ h.generic)).U)
      (hperiod : letI := affine_sft D (Sp.map ρ ≫ h.generic)
        SevenPeriod (J₀ D (Sp.map ρ ≫ h.generic)))
      (hi : Infinite (Skeleton (restrictStack F h.generic).EssImageSubcategory)) :
      Realized P (topologicalKrullDim (R₀ D (Sp.map ρ ≫ h.generic)).U)

theorem minima :
    IsLeast {d | Realized.{0,0} AlgebraicGeometry.IsReduced d} 2 ∧
    IsLeast {d | Realized.{0,0} nnNormal d} 3 := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [← sharp_examples.1.2.2.2.2]
    exact Realized.atPlace K₀ rows excluded presentation surfaceD (points surfaceP)
      (identityTests surfaceP) embedding sharp_examples.1.2.2.1 sharp_examples.1.2.1 surface_classes
  · intro d hd
    cases hd with
    | atPlace K rows S h D F t ρ _ hp hi => exact reduced_lower_bound K rows S h D F t ρ hp hi
  · rw [← sharp_examples.2.2.2.2]
    exact Realized.atPlace K₀ rows excluded presentation coneD (points coneP)
      (identityTests coneP) embedding sharp_examples.2.2.2.1 sharp_examples.2.2.1 cone_classes
  · intro d hd
    cases hd with
    | atPlace K rows S h D F t ρ hn hp hi => exact normal_lower_bound K rows S h D F t ρ hn hp hi

/-- The additional demand on a composite is tested only on points. Neither
quasi-finiteness nor finiteness of the resolution is assumed. -/
theorem finite_resolution {k : Type} [Field k] [IsAlgClosed k] {X Y : SchFT k}
    (f : Y ⟶ X) [IsProper f.hom] {T : Type w} (period : X.ratPt → T)
    (hf : ∀ t, {y : Y.ratPt | period (f.pt y) = t}.Finite) :
    IsFinite f.hom ∧ (AlgebraicGeometry.IsReduced Y.X → nnNormal X.X →
      Scheme.BirationalOver f.hom (𝟙 X.X) → IsIso f.hom) := by
  refine ⟨finite_of_finite_composite f period hf, ?_⟩
  intro hr hn hb
  exact iso_of_finite_composite_normal f hn hb period hf

end Q478.TheoremSeven.Seven56
end
