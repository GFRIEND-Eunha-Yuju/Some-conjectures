import TestComponent54Diagram
import TestEtale54CertificateAmbient
import TestComponent53Node

/-! # No persistent-singularities branch for arithmetic action components
Use the original place to choose and resolve the ambient atlas. All witnesses
for the strict transform are produced before the finite window is chosen.
Neither the node nor its normalization is assumed to have isolated singularities. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry Q478.External Positive Positive.Active Positive.PathGeneration
open Positive.Whole Positive.Whole.Seven44 NumberField ZeroJoin
open scoped ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open Positive.TheoremSix.Isolated Normal46 Normal50 Component51
open AtlasAction AtlasAction.ArithmeticStage HypothesisCut
variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  [NumberField K] [GroupoidLaws D] [LocallyOfFiniteType D.p] [QuasiCompact D.t] [QuasiSeparated D.t]
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffineHom D.p]

/-- The only alternative is an actual failed window in the original complex
    atlas at the same dimension. There is no bound on the dimension here. -/
theorem connected_certificate_or_failure [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) {z : Z ⟶ Sp K} {a : Z ⟶ D.U}
    (e : z ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift z a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z) (A : AtlasAction D a z)
    (hc : A.SaturatedConnected) : HasAtlasCertificate D a z ∨
      FailedWindow J (topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0})) := by
  have := node_isAffineHom e
  have := node_locallyOfFiniteType e
  have sx := IsPullback.of_hasPullback b D.p
  let r := AtlasReduction.ι (pullback b D.p)
  have er : (r ≫ pullback.fst b D.p) ≫ b = (r ≫ pullback.snd b D.p) ≫ D.p := by
    rw [Category.assoc,sx.w,Category.assoc]
  obtain ⟨B⟩ := reduced_ambient_action sx
  obtain ⟨i,hi,_,wi,ei⟩ := node_to_reduction sx e A B
  have hf := reduced_ambient_finite sx P dim
  obtain ⟨F,hF,h,W,v,y,hy,s,O,N,q,H,Y,σ,f,m,sub,ds,sat,hn,pr,iso,hd,hq,sm,wf,wm,eq⟩ :=
    ambient_diagram er ei wi hc pos (hf.subset (fun _ hx ↦ hx.2))
  let j := Sp.map (IntermediateField.inclusion h).toRingHom
  have ey : y ≫ j ≫ b = (v ≫ a) ≫ D.p := by
    rw [← Category.assoc,← s.w,Category.assoc,e,Category.assoc]
  have := node_isReduced_baseChange e s
  have := node_relative_closed_baseChange e s ey
  obtain ⟨τ,he⟩ := extend_place h ρ
  have PF : RelativeScalarAtlas D (Sp.map τ ≫ j ≫ b) J := by
    rw [← Category.assoc,he]; exact P
  rcases Etale54.certificate_of_ambient_or_failure τ PF dim hp ey (positive_field_pullback s pos)
      (A.baseChange s) O sub ds sat q hn hd hq f wf m wm eq with good | fail
  · exact Or.inl (certificate_trans s good)
  · have sc := (IsPullback.of_hasPullback y (Sp.map τ)).paste_horiz s
    rw [he] at sc
    have d := IsHomeomorph.topologicalKrullDim_eq _ sc.isoPullback.hom.homeomorph.isHomeomorph
    exact Or.inr (d ▸ fail)

#print axioms connected_certificate_or_failure
end Positive.Whole.Component52
end
