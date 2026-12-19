import TestEtale54Certificate

/-! # An arithmetic smooth ambient map supplies both complex comparison maps
The ambient scheme only needs to be smooth over the number field. Neither
of the maps into the two atlases needs to be a modification or equivariant. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry Q478.External Positive Positive.Active Positive.PathGeneration
open Positive.Whole Positive.Whole.Seven44 NumberField ZeroJoin
open scoped ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Etale54
open Normal46 AtlasAction HypothesisCut Component52
variable {S Z N Y : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {z : Z ⟶ Sp K} {a : Z ⟶ D.U}
  [NumberField K] [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t]

/-- The two maps over the place are obtained from the arithmetic triangle by the
universal properties of the field-change square and the object square of `P`. -/
theorem certificate_of_ambient_or_failure [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) (e : z ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift z a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z) (A : AtlasAction D a z)
    (O : Z.Opens) (sub : letI := node_locallyOfFiniteType e; O ≤ z.smoothLocus)
    (ds : Dense (O : Set Z)) (sat : A.Saturated O)
    (q : N ⟶ Z) [IsProjective q] [IsIso (q ∣_ O)] (hn : nnNormal N)
    (hd : Dense ((q ⁻¹ᵁ O : N.Opens) : Set N))
    {B : AtlasAction D (q ≫ a) (q ≫ z)} (hb : B.Equivariant A q)
    {σ : Y ⟶ Sp K} [Smooth σ] (f : Y ⟶ D.U) (wf : σ ≫ b = f ≫ D.p)
    (m : N ⟶ Y) (wm : m ≫ σ = q ≫ z) (eq : m ≫ f = q ≫ a) :
    HasAtlasCertificate D a z ∨
      FailedWindow J (topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0})) := by
  let v := pullback.fst (q ≫ z) (Sp.map ρ)
  let r := pullback.snd (q ≫ z) (Sp.map ρ)
  let w := pullback.fst σ (Sp.map ρ)
  let t := pullback.snd σ (Sp.map ρ)
  have sy := IsPullback.of_hasPullback σ (Sp.map ρ)
  have : Smooth t := MorphismProperty.of_isPullback (P := @Smooth) sy (inferInstance : Smooth σ)
  have fm : (v ≫ m) ≫ σ = r ≫ Sp.map ρ := by
    rw [Category.assoc,wm]; exact pullback.condition
  let mc := sy.lift (v ≫ m) r fm
  have em : mc ≫ w = v ≫ m := sy.lift_fst ..
  have ff : t ≫ Sp.map ρ ≫ b = (w ≫ f) ≫ D.p := by
    rw [← Category.assoc,← sy.w,Category.assoc,wf,Category.assoc]
  let fc := P.base.lift t (w ≫ f) ff
  have ef : fc ≫ P.u = w ≫ f := P.base.lift_snd ..
  refine certificate_on_or_failure ρ P dim hp e pos A O sub ds sat q hn hd hb
    (σ := t) fc (P.base.lift_fst ..) mc (sy.lift_snd ..) ?_
  rw [ef,← Category.assoc,em,Category.assoc,eq]

#print axioms certificate_of_ambient_or_failure
end Positive.TheoremSix.Isolated.Etale54
end
