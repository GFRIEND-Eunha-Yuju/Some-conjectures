import TestComponent52Close

/-! # Isolated singularities: the entire closed node, not just a component
The ambient dimension is unrestricted. For a positive-dimensional node
with isolated singularities, dimension at most two on the complexified
node suffices. No normality assumption on either space is used. -/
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
namespace Positive.Whole.Component52
open Positive.TheoremSix.Isolated Normal46 Normal50 Component51 AtlasAction.ArithmeticStage
variable {S : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}

open HypothesisCut
variable [NumberField K] [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t]

theorem certificate_of_isolated_node [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) {Z : Scheme.{0}} {z : Z ⟶ Sp K} {a : Z ⟶ D.U}
    (e : z ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift z a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z) (A : AtlasAction D a z)
    (hf : letI := node_locallyOfFiniteType e; (closedPoints Z \ (z.smoothLocus : Set Z)).Finite)
    (hd : topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) ≤ 2) :
    HasAtlasCertificate D a z := by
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
  obtain ⟨M,p,proj,_,iso,_,sm,qc,get⟩ :=
    reduce_to_smooth_sheet e hf sz (A.baseChange_equivariant sz)
  obtain ⟨U,_,T,O,V,g,τ,j,wj,_,_,_,_,op,dj,_,_,_,ft,et,_,_,ret,extend⟩ :=
    extension_problem ec P (A.baseChange sz) (positive_field_pullback sz pos) hd dim hp p
  have := IsProjective.isProper p
  have : IsSeparated (U.ι ≫ p ≫ π) := by infer_instance
  have : IsSFT (U.ι ≫ p ≫ π) := {}
  exact get (extend (extend_of_returns g τ j wj ret))

omit [NumberField K] [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t] in
/-- The bound for a node follows directly from its relative closed immersion. -/
theorem node_dim_at_place (ρ : K →+* ℂ) (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (hd : topologicalKrullDim R.U ≤ 2) {Z : Scheme.{0}} {z : Z ⟶ Sp K} {a : Z ⟶ D.U}
    (e : z ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift z a e)] :
    topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) ≤ 2 := by
  let u := pullback.fst z (Sp.map ρ)
  let π := pullback.snd z (Sp.map ρ)
  have sz := IsPullback.of_hasPullback z (Sp.map ρ)
  have ec : π ≫ Sp.map ρ ≫ b = (u ≫ a) ≫ D.p := by
    rw [← Category.assoc,← sz.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sz ec
  let j := pullback.lift π (u ≫ a) ec ≫ P.base.isoPullback.inv
  exact j.dim_le_of_locallyQuasiFinite.trans hd

#print axioms certificate_of_isolated_node
#print axioms node_dim_at_place
end Positive.Whole.Component52
end
