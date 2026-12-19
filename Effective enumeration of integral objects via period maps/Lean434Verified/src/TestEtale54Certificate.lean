import TestEtale54On

/-! # Descent on the specified open of an arithmetic node
The smooth comparison need only be given on the ordinary complex fibre of `N`.
Construct the map between the two complex fibres, its action and its window;
use exactly that action and that open in the projective certificate. -/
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

/-- Descend a successful window on the complex fibre of the given normal model.
The failure branch retains the dimension of the complex node, not the ambient atlas. -/
theorem certificate_on_or_failure [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) (e : z ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift z a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z) (A : AtlasAction D a z)
    (O : Z.Opens) (sub : letI := node_locallyOfFiniteType e; O ≤ z.smoothLocus)
    (ds : Dense (O : Set Z)) (sat : A.Saturated O)
    (q : N ⟶ Z) [IsProjective q] [IsIso (q ∣_ O)] (hn : nnNormal N)
    (hd : Dense ((q ⁻¹ᵁ O : N.Opens) : Set N))
    {B : AtlasAction D (q ≫ a) (q ≫ z)} (hb : B.Equivariant A q)
    {σ : Y ⟶ Sp ℂ} [Smooth σ] (f : Y ⟶ J.obj.X) (wf : f ≫ J.obj.π = σ)
    (m : pullback (q ≫ z) (Sp.map ρ) ⟶ Y) (wm : m ≫ σ = pullback.snd (q ≫ z) (Sp.map ρ))
    (eq : m ≫ f ≫ P.u = pullback.fst (q ≫ z) (Sp.map ρ) ≫ q ≫ a) :
    HasAtlasCertificate D a z ∨
      FailedWindow J (topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0})) := by
  have := node_isAffineHom e
  have := node_locallyOfFiniteType e
  have := IsProjective.isProper q
  let u := pullback.fst z (Sp.map ρ)
  let π := pullback.snd z (Sp.map ρ)
  have sz := IsPullback.of_hasPullback z (Sp.map ρ)
  have := node_isReduced_baseChange e sz
  have : IsSFT π := {}
  have : IsAffine (pullback z (Sp.map ρ)) := isAffine_of_isAffineHom π
  have ec : π ≫ Sp.map ρ ≫ b = (u ≫ a) ≫ D.p := by
    rw [← Category.assoc,← sz.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sz ec
  let v := pullback.fst (q ≫ z) (Sp.map ρ)
  let r := pullback.snd (q ≫ z) (Sp.map ρ)
  have sc := IsPullback.of_hasPullback (q ≫ z) (Sp.map ρ)
  have w : (v ≫ q) ≫ z = r ≫ Sp.map ρ := (Category.assoc ..).trans sc.w
  let p := sz.lift (v ≫ q) r w
  have wp : p ≫ π = r := sz.lift_snd ..
  have sn : IsPullback v p q u := by
    refine IsPullback.of_bot ?_ (sz.lift_fst ..).symm sz
    rw [wp]; exact sc
  have s := sn.paste_vert sz
  have := MorphismProperty.of_isPullback (P := @IsProjective) sn (inferInstance : IsProjective q)
  have := modification_isIso_baseChange sn (inferInstance : IsIso (q ∣_ O))
  have hs : u ⁻¹ᵁ O ≤ π.smoothLocus := by
    rw [← smoothLocus_field_pullback sz]
    exact fun _ hx ↦ sub hx
  have hu : ((A.baseChange sz).compBase (Sp.map ρ)).Equivariant A u := A.baseChange_equivariant sz
  have sat' := hu.saturated_preimage sat
  have he : v ⁻¹ᵁ (q ⁻¹ᵁ O) = p ⁻¹ᵁ (u ⁻¹ᵁ O) := by
    rw [← Scheme.Hom.comp_preimage,sn.w,Scheme.Hom.comp_preimage]
  have hd' := modification_dense_baseChange (O := q ⁻¹ᵁ O) s hd
  rw [he] at hd'
  obtain ⟨L,⟨hv,hl⟩,_⟩ := Equivariant.existsUnique_baseChange_map hb sz sn hu
  have eq' : m ≫ f ≫ P.u = p ≫ u ≫ a := by
    rw [eq,← Category.assoc, sn.w,Category.assoc]
  rcases window_on_or_failure ec P (A.baseChange sz) (positive_field_pullback sz pos) dim hp
      (u ⁻¹ᵁ O) hs (modification_dense_baseChange sz ds) sat' p (nnNormal_fieldExtension s hn)
      f wf m (wm.trans wp.symm) eq' hd' hl with hw | fail
  · left
    refine ProjectiveModel.certificate e q B hb O sat ds inferInstance s hv ?_
    rw [he]; exact hw
  · exact Or.inr fail

#print axioms certificate_on_or_failure
end Positive.TheoremSix.Isolated.Etale54
end
