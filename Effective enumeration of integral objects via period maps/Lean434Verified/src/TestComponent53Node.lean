import TestComponent53Window
import TestSplit53Node

/-! # The two remaining obstructions on an arbitrary arithmetic node -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open Q478.External Positive Positive.Active Positive.PathGeneration
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44
open NumberField ZeroJoin
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open Positive.TheoremSix.Isolated Normal46 Normal50 Component51 Component52
open AtlasAction AtlasAction.ArithmeticStage HypothesisCut
variable {S Z X M : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  [NumberField K] [GroupoidLaws D] [LocallyOfFiniteType D.p] [QuasiCompact D.t] [QuasiSeparated D.t]

section Comparison
variable {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z] [IsAffineHom z]
  [AlgebraicGeometry.IsReduced Z] {σ : K →+* ℂ} {u : X ⟶ Z} {π : X ⟶ Sp ℂ} [IsSFT π]
  {α : X ⟶ D.U} {A : AtlasAction D a z} {C : AtlasAction D α π}

/-- The complex test uses the specified place even though the arithmetic
    modification may first require a finite extension. -/
theorem reduce_after_finite (e : z ≫ b = a ≫ D.p) (N : ArithmeticStage A)
    [IsFinite N.p] (hn : nnNormal N.X)
    (hf : (closedPoints N.X \ ((N.p ≫ z).smoothLocus : Set N.X)).Finite)
    (sz : IsPullback u π z (Sp.map σ)) (hu : (C.compBase (Sp.map σ)).Equivariant A u) :
    ∃ (M : Scheme.{0}) (p : M ⟶ X), IsProjective p ∧ Surjective p ∧
      IsIso (p ∣_ π.smoothLocus) ∧ Dense ((p ⁻¹ᵁ π.smoothLocus : M.Opens) : Set M) ∧
      Smooth (p ≫ π) ∧ QuasiCompact (p ≫ π) ∧
      (HasTargetSheet C p → HasAtlasCertificate D a z) := by
  obtain ⟨F,hF,h,res⟩ := arithmetic_after_finite e N hn hf
  let i := Sp.map (IntermediateField.inclusion h).toRingHom
  let v := pullback.fst z i
  let y := pullback.snd z i
  have s : IsPullback v y z i := IsPullback.of_hasPullback z i
  have := isReduced_field_baseChange s
  obtain ⟨M,r,L,k,proj,sur,iso,dr,sm,hn,hk⟩ := res v y s
  obtain ⟨τ,w,_,sw,hw⟩ := lift_place s sz hu
  have ey : y ≫ i ≫ b = (v ≫ a) ≫ D.p := by
    rw [← Category.assoc,← s.w,Category.assoc,e,Category.assoc]
  obtain ⟨hp,onto,ip,dp,sp,qc,get⟩ := comparison_fibre ey L hn sw hw dr hk
  exact ⟨_,_,hp,onto,ip,dp,sp,qc,fun h ↦ certificate_trans s (get h)⟩
end Comparison

/-- Simultaneous failure of the two geometric procedures. The second clause
    is nonvacuous and concerns *every* finite normal equivariant stage. -/
def PersistentSingularities {z : Z ⟶ Sp K} [LocallyOfFiniteType z] {a : Z ⟶ D.U}
    (A : AtlasAction D a z) : Prop :=
  (closedPoints Z \ (z.smoothLocus : Set Z)).Infinite ∧
  (∃ N : ArithmeticStage A, IsFinite N.p ∧ nnNormal N.X) ∧
  ∀ (N : ArithmeticStage A) [IsFinite N.p], nnNormal N.X →
    2 < topologicalKrullDim N.X ∧
    (closedPoints N.X \ ((N.p ≫ z).smoothLocus : Set N.X)).Infinite

variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffineHom D.p]

/-- Neither a dimension bound nor an isolated-singularity assumption on the
    arithmetic node is imposed. Failure has a concrete witness on the same node. -/
theorem certificate_or_obstruction [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) {Z : Scheme.{0}} {z : Z ⟶ Sp K} {a : Z ⟶ D.U}
    (e : z ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift z a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z) (A : AtlasAction D a z)
    : HasAtlasCertificate D a z ∨ FailedWindow J (topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0})) ∨
      (letI := node_locallyOfFiniteType e; PersistentSingularities A) := by
  have := node_isAffineHom e
  have := node_locallyOfFiniteType e
  let u := pullback.fst z (Sp.map ρ)
  let π := pullback.snd z (Sp.map ρ)
  have sz := IsPullback.of_hasPullback z (Sp.map ρ)
  have := node_isReduced_baseChange e sz
  have : IsSFT π := {}
  have : IsAffine (pullback z (Sp.map ρ)) := isAffine_of_isAffineHom π
  have ec : π ≫ Sp.map ρ ≫ b = (u ≫ a) ≫ D.p := by
    rw [← Category.assoc,← sz.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sz ec
  by_cases good : HasAtlasCertificate D a z
  · exact Or.inl good
  right
  by_cases bad : FailedWindow J (topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}))
  · exact Or.inl bad
  right
  have impossible : ∀ {M : Scheme.{0}} (p : M ⟶ pullback z (Sp.map ρ)) [IsProjective p]
      [IsIso (p ∣_ π.smoothLocus)] [Smooth (p ≫ π)] [QuasiCompact (p ≫ π)],
      (HasTargetSheet (A.baseChange sz) p → HasAtlasCertificate D a z) → False := by
    intro M p _ _ _ _ get
    exact good (get ((sheet_or_failed_window ec P (A.baseChange sz)
      (positive_field_pullback sz pos) dim hp p).resolve_right bad))
  refine ⟨?_,?_,?_⟩
  · intro hf
    obtain ⟨M,p,proj,_,iso,_,sm,qc,get⟩ :=
      reduce_to_smooth_sheet e hf sz (A.baseChange_equivariant sz)
    exact impossible p get
  · have : IsAffine Z := isAffine_of_isAffineHom z
    obtain ⟨N,q,hn,hq,_,eq,_⟩ := (start A).normal_refinement
    refine ⟨N,?_,hn⟩
    have : IsFinite (start A).p := by change IsFinite (𝟙 Z); infer_instance
    rw [← eq]; infer_instance
  · intro N _ hn
    have hi : (closedPoints N.X \ ((N.p ≫ z).smoothLocus : Set N.X)).Infinite := by
      intro hf
      obtain ⟨M,p,proj,_,iso,_,sm,qc,get⟩ :=
        reduce_after_finite e N hn hf sz (A.baseChange_equivariant sz)
      exact impossible p get
    refine ⟨lt_of_not_ge fun d ↦ hi ?_,hi⟩
    have : IsAffine Z := isAffine_of_isAffineHom z
    have fin := (Q478.TheoremSeven.isolated_of_normal_surface (N.p ≫ z) hn d).1
    exact fin.subset fun _ hx ↦ hx.2

#print axioms reduce_after_finite
#print axioms certificate_or_obstruction
end Positive.Whole.Split53
end
