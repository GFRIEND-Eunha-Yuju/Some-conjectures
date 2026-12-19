import TestComponent51Field
import WholeComponent
import TestProgram50

/-! # Testing only action-connected components over the ground field

The certificate is required on one positive-dimensional saturated clopen
inside each node. No assumption is made about geometric connectedness. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open Q478.External Positive Positive.Active Positive.PathGeneration
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44
open NumberField ZeroJoin
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.Whole.Component51
open Positive.TheoremSix.Isolated.Normal46
variable {S : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}

/-- Every action is tested on the arithmetic node itself. -/
def ConnectedTests (D : Atlas S) (b : Sp K ⟶ S) : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (a : Z ⟶ D.U) (e : z ≫ b = a ≫ D.p)
    [IsClosedImmersion (pullback.lift z a e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → ∀ A : AtlasAction D a z, A.SaturatedConnected →
    HasAtlasCertificate D a z

variable [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t]

omit [QuasiCompact D.t] [QuasiSeparated D.t] in
theorem condition_iff_connected : CertificateCondition D b ↔ ConnectedTests D b := by
  constructor
  · intro h Z z a e _ _ pos A _
    exact h Z z a e pos ((nodeSaturated_iff D a z).mpr ⟨A.act,A.over,A.source⟩)
  intro h Z z a e _ _ pos hs
  obtain ⟨ha,hft,_⟩ := node_affine_finiteType e
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨A⟩ := atlasAction_of_saturated D a z (by
    intro P x y h₁ h₂
    apply (cancel_mono (prod.lift z a)).mp
    apply prod.hom_ext <;> simp only [Category.assoc,prod.lift_fst,prod.lift_snd,h₁,h₂]) hs
  have := LocallyOfFiniteType.isLocallyNoetherian z
  have : AlgebraicGeometry.IsNoetherian Z := {}
  obtain ⟨V,hV,hpos⟩ := A.exists_positive_component pos
  have := hV.closed
  have ev : (V.ι ≫ z) ≫ b = (V.ι ≫ a) ≫ D.p := by rw [Category.assoc,e,Category.assoc]
  have : IsClosedImmersion (pullback.lift (V.ι ≫ z) (V.ι ≫ a) ev) := by
    have eq : pullback.lift (V.ι ≫ z) (V.ι ≫ a) ev = V.ι ≫ pullback.lift z a e := by
      apply pullback.hom_ext <;> simp
    rw [eq]; infer_instance
  exact extend_field A V.ι (h _ _ _ ev hpos hV.action hV.connected)

/-- A surface test is needed only if the node contains an entire surface
component of the generic chart. No projectivity requirement on the input. -/
def SurfaceTests (D : Atlas S) (b : Sp K ⟶ S) : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (a : Z ⟶ D.U) (e : z ≫ b = a ≫ D.p)
    [IsClosedImmersion (pullback.lift z a e)] [AlgebraicGeometry.IsReduced Z],
    ∀ A : AtlasAction D a z, A.SaturatedConnected → topologicalKrullDim Z = 2 →
    (∃ C ∈ irreducibleComponents (pullback b D.p : Scheme.{0}),
      topologicalKrullDim ↥C = 2 ∧ C ⊆ range (pullback.lift z a e)) →
    HasAtlasCertificate D a z

theorem of_projective (h : ProjectiveSurfaceNodes D b) : SurfaceTests D b := by
  intro Z z a e _ _ A _ hz hc
  have pos : 0 < topologicalKrullDim Z := by rw [hz]; norm_num
  exact certificate_of_after_extension e (h Z z a e pos
    ((nodeSaturated_iff D a z).mpr ⟨A.act,A.over,A.source⟩) hz hc)

variable [NumberField K] {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffine R.U]

theorem condition_iff_surface (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J) (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J) :
    CertificateCondition D b ↔ (PersistentCurve J → SurfaceTests D b) := by
  rw [condition_iff_connected]
  constructor
  · intro h _ Z z a e _ _ A hA hz _
    exact h Z z a e (by rw [hz]; norm_num) A hA
  intro h Z z a e _ _ pos A hA
  have hs : NodeSaturated D a z := (nodeSaturated_iff D a z).mpr ⟨A.act,A.over,A.source⟩
  rcases normalized_or_surface ρ P hn hd hp e pos hs with ok | ⟨hz,bad,hcomp⟩
  · exact ok.forget
  · exact h bad Z z a e A hA hz hcomp

#print axioms condition_iff_connected
#print axioms condition_iff_surface
end Positive.Whole.Component51
end
