import WholeComplexPlace
import WholeImmersedWindow
import DeepRegularSearch
import PlaceBoundary

/-! # The normalization certificate from an estimate at one complex place

The local lifts are needed only at the chosen place. The sheet estimate is
an additional geometric hypothesis, not a field of `RealLocalLift`.
In particular no arithmetic specialization data are hypotheses here.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open Positive.Active Positive.PathGeneration Positive.Output
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe i
namespace Positive.Whole
variable {K : IntermediateField ℚ ℂ} [NumberField K]
section Geometry
variable {S : Scheme.{0}} {D : Atlas S} {b : Sp K ⟶ S} [GroupoidLaws D]
  [IsAffineHom D.p] [LocallyOfFiniteType D.p] (ρ : K →+* ℂ)
  [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))

/-- Construct the whole complex window on every positive-dimensional
saturated arithmetic node, using only one embedding of the ground field. -/
theorem complex_patches_of_lift (est : L.cover.SheetEstimate) : ComplexPatches D b := by
  apply complex_patches_of_place (D := D) (b := b) ρ
  intro Y y c ec ha hy hr hc _ B N _ C
  exact N.window_of_real_local_lift ec C L est

/-- A single completion per immersed patch suffices; the monodromy
divisor is the one determined by the given local lifts. -/
theorem complex_patches_of_boundary (big : PlaceBoundary.BigOnSome L.cover) :
    ComplexPatches D b :=
  complex_patches_of_lift ρ L (L.cover.sheetEstimate_of_deep
    (L.cover.deepEstimate_of_single (L.cover.singleModelEstimate_of_big_boundary big)))
end Geometry

section Search
variable {s : List (𝓞 K)} {D : Atlas (placeOpen K s).toScheme}
  [GroupoidLaws D] {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- The place and the lift are existential, and the estimate refers to that
same lift. They are not part of the code searched by the program. -/
def EstimatedLift : Prop :=
  ∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    ∃ L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)), L.cover.SheetEstimate

def BigBoundaryLift : Prop :=
  ∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    ∃ L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)),
      PlaceBoundary.BigOnSome L.cover

omit [NumberField K] [GroupoidLaws D] in
theorem BigBoundaryLift.estimated (h : BigBoundaryLift.{i} T b) : EstimatedLift.{i} T b := by
  obtain ⟨ρ,L,big⟩ := h
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  exact ⟨ρ,L,L.cover.sheetEstimate_of_deep
    (L.cover.deepEstimate_of_single (L.cover.singleModelEstimate_of_big_boundary big))⟩

theorem patches_of_estimated_lift (h : EstimatedLift.{i} T b) : ComplexPatches D b := by
  obtain ⟨ρ,L,est⟩ := h
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  exact complex_patches_of_lift ρ L est

theorem condition_of_estimated_lift (h : EstimatedLift.{i} T b) : CertificateCondition D b :=
  chart_condition_of_complex T (patches_of_estimated_lift T b h)

theorem certificates_of_estimated_lift (h : EstimatedLift.{i} T b) : Certificates T b :=
  certificates_of_complex T (patches_of_estimated_lift T b h)

theorem condition_of_big_boundary_lift (h : BigBoundaryLift.{i} T b) : CertificateCondition D b :=
  condition_of_estimated_lift T b (h.estimated T b)
end Search

#print axioms complex_patches_of_lift
#print axioms complex_patches_of_boundary
#print axioms BigBoundaryLift.estimated
#print axioms patches_of_estimated_lift
#print axioms condition_of_estimated_lift
#print axioms certificates_of_estimated_lift
#print axioms condition_of_big_boundary_lift
end Positive.Whole
end
