import TestSplit53Compare
import TestComponent53Node

/-! # Failure of the comparison method at every arithmetic extension

Ordinary smooth blowups exist. If no certificate and no failed window occur,
every such choice, even after multiplying its centre and extending the number
field, has an explicit closed point of non-principality on the arrow space. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open Q478.External Positive Positive.Active Positive.PathGeneration
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44
open NumberField ZeroJoin
open Positive.TheoremSix
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open Positive.TheoremSix.Isolated Normal46 Normal50 Component51 Component52
open AtlasAction AtlasAction.ArithmeticStage HypothesisCut
variable {S Z X M : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}

/-- The first clause rules out vacuity. The second detects failure for every
    smooth choice of `I`, even after allowing any further Cartier-on-open factor. -/
def ProductObstruction {z : Z ⟶ Sp K} [LocallyOfFiniteType z] {a : Z ⟶ D.U}
    (A : AtlasAction D a z) : Prop :=
  (∃ I : Z.IdealSheafData, (I.comap z.smoothLocus.ι).IsCartier ∧ Smooth (I.π ≫ z)) ∧
  ∀ (I H : Z.IdealSheafData), (I.comap z.smoothLocus.ι).IsCartier → Smooth (I.π ≫ z) →
    (H.comap z.smoothLocus.ι).IsCartier →
    ∃ x ∈ closedPoints (pullback D.t ((I * H).π ≫ a) : Scheme.{0}),
      (pullback.snd D.t ((I * H).π ≫ a) ≫ (I * H).π) x ∉ z.smoothLocus ∧
      ∀ t, ((I * H).comap (actionPullbackMap D.t a (I * H).π rfl ≫ A.act)).stalk x ≠ Ideal.span {t}

section Comparison
variable [GroupoidLaws D] {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z]
  [AlgebraicGeometry.IsReduced Z] [IsAffine Z]

/-- Exact obstruction for a two-stage comparison over the original field.
    Only the first stage has an action; only the second has to be smooth. -/
theorem comparison_iff_no_obstruction (A : AtlasAction D a z) :
    (∃ (M : Scheme.{0}) (r : M ⟶ Z) (L : ArithmeticStage A) (m : L.X ⟶ M),
      IsProjective r ∧ Surjective r ∧ IsIso (r ∣_ z.smoothLocus) ∧
      Dense ((r ⁻¹ᵁ z.smoothLocus : M.Opens) : Set M) ∧ Smooth (r ≫ z) ∧
      nnNormal L.X ∧ m ≫ r = L.p) ↔ ¬ ProductObstruction A := by
  have := LocallyOfFiniteType.isLocallyNoetherian z
  have : IsQuasiProjective z := IsQuasiProjective.of_affine _
  have hd := z.dense_smoothLocus_of_perfectField
  constructor
  · rintro ⟨M,r,L,m,pr,_,iso,d,sm,hn,hm⟩ ⟨_,bad⟩
    have := Smooth.isReduced (r ≫ z)
    obtain ⟨I,_,ci,br⟩ := modification_blowup r hd d
    obtain ⟨H,ch,ok⟩ := (comparison_iff_product A ci br).mp ⟨L,m,hn,hm⟩
    let g := br.lift I.π I.isBlowup_π.isCartier
    have e : g ≫ r = I.π := br.lift_fac ..
    have := br.isIso I.isBlowup_π g e
    have si : Smooth (I.π ≫ z) := by rw [← e,Category.assoc]; infer_instance
    obtain ⟨x,hx,out,hbad⟩ := bad I H ci si ch
    obtain ⟨t,ht⟩ := ok x hx out
    exact hbad t ht
  intro h
  by_contra fail
  apply h
  refine ⟨exists_smooth_blowup z,fun I H ci sm ch ↦ ?_⟩
  by_contra! ok
  obtain ⟨L,m,hn,hm⟩ := (comparison_iff_product A ci I.isBlowup_π).mpr ⟨H,ch,ok⟩
  have := I.isBlowup_π.isProjective (Scheme.IdealSheafData.fg I) z
  have := Incidence49.blowup_isIso_on ci
  have := L.surj
  have sur : Surjective I.π := by
    constructor
    intro x
    obtain ⟨v,hv⟩ := L.p.surjective x
    exact ⟨m v,show (m ≫ I.π) v = x by rw [hm,hv]⟩
  exact fail ⟨_,I.π,L,m,inferInstance,sur,inferInstance,lift_dense I.isBlowup_π hd,sm,hn,hm⟩
end Comparison

variable [NumberField K] [GroupoidLaws D] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t] {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffineHom D.p]

/-- No dimension bound on the closed node and no isolated-singularity
    hypothesis on it. In the arithmetic failure branch, bad arrow points
    persist over *every* number-field extension, at the original place. -/
theorem certificate_or_bad_products [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) {Z : Scheme.{0}} {z : Z ⟶ Sp K} {a : Z ⟶ D.U}
    (e : z ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift z a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z) (A : AtlasAction D a z) :
    HasAtlasCertificate D a z ∨ FailedWindow J (topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0})) ∨
      (letI := node_locallyOfFiniteType e; PersistentSingularities A ∧
        ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (h : K ≤ F)
          {Y : Scheme.{0}} (v : Y ⟶ Z) (y : Y ⟶ Sp F) [LocallyOfFiniteType y]
          (s : IsPullback v y z (Sp.map (IntermediateField.inclusion h).toRingHom)),
          ProductObstruction (A.baseChange s)) := by
  have := node_isAffineHom e
  have := node_locallyOfFiniteType e
  by_cases good : HasAtlasCertificate D a z
  · exact Or.inl good
  right
  by_cases bad : FailedWindow J (topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}))
  · exact Or.inl bad
  refine Or.inr ⟨((certificate_or_obstruction ρ P dim hp e pos A).resolve_left good).resolve_left bad,?_⟩
  intro F hF h Y v y ft s
  have := isReduced_field_baseChange s
  have : IsAffineHom y := MorphismProperty.of_isPullback (P := @IsAffineHom) s inferInstance
  have : IsAffine Y := isAffine_of_isAffineHom y
  by_contra no
  obtain ⟨M,r,L,k,proj,sur,iso,dr,sm,hn,hk⟩ := (comparison_iff_no_obstruction (A.baseChange s)).mpr no
  let u := pullback.fst z (Sp.map ρ)
  let π := pullback.snd z (Sp.map ρ)
  have sz := IsPullback.of_hasPullback z (Sp.map ρ)
  have := node_isReduced_baseChange e sz
  have : IsSFT π := {}
  have : IsAffine (pullback z (Sp.map ρ)) := isAffine_of_isAffineHom π
  have ec : π ≫ Sp.map ρ ≫ b = (u ≫ a) ≫ D.p := by
    rw [← Category.assoc,← sz.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sz ec
  obtain ⟨τ,w,_,sw,hw⟩ := lift_place s sz (A.baseChange_equivariant sz)
  have ey : y ≫ Sp.map (IntermediateField.inclusion h).toRingHom ≫ b = (v ≫ a) ≫ D.p := by
    rw [← Category.assoc,← s.w,Category.assoc,e,Category.assoc]
  obtain ⟨hp',_,ip,_,sp,qc,get⟩ := comparison_fibre ey L hn sw hw dr hk
  have sheet := (sheet_or_failed_window ec P (A.baseChange sz) (positive_field_pullback sz pos)
    dim hp (pullback.snd r w)).resolve_right bad
  exact good (certificate_trans s (get sheet))

#print axioms comparison_iff_no_obstruction
#print axioms certificate_or_bad_products
end Positive.Whole.Split53
end
