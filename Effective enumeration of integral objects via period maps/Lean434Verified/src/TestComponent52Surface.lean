import TestComponent52Apply
import TestSplit52Node
import TestComponent51Program

/-! # A necessary geometric obstruction on the specified complex surface

Failure of the node criterion would force a *single smooth projective
modification* of a closed node on which no finite étale sheet has an
invariant dominant map to any open target.  The absence is universal over
covers, but is not asserted on arbitrary unrelated resolutions. -/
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

/-- The obstruction is entirely complex, with the actual map to the reduced
atlas. In particular no arithmetic certificate occurs in this predicate. -/
def SheetObstruction (D : Atlas S) (J : ComplexAtlas R) (base : R.U ⟶ D.U) : Prop :=
  ∃ (X : Scheme.{0}) (π : X ⟶ Sp ℂ) (_ : IsSFT π) (_ : AlgebraicGeometry.IsReduced X)
    (l : X ⟶ J.reduced.obj.X) (_ : IsClosedImmersion l) (_ : l ≫ J.reduced.obj.π = π)
    (c : X ⟶ D.U) (_ : l ≫ AtlasReduction.ι R.U ≫ base = c) (C : AtlasAction D c π),
    topologicalKrullDim X = 2 ∧
    (∃ B ∈ irreducibleComponents J.reduced.obj.X, topologicalKrullDim ↥B = 2 ∧ B ⊆ range l) ∧
    ((π.smoothLocus : Set X)ᶜ).Finite ∧
    ∃ (M : Scheme.{0}) (p : M ⟶ X), IsProjective p ∧ Surjective p ∧
      IsIso (p ∣_ π.smoothLocus) ∧ Dense ((p ⁻¹ᵁ π.smoothLocus : M.Opens) : Set M) ∧
      Smooth (p ≫ π) ∧ QuasiCompact (p ≫ π) ∧ ¬ HasTargetSheet C p

private theorem finite_bad_transfer {X : Scheme.{0}} {s t : X ⟶ Sp ℂ}
    [LocallyOfFinitePresentation s] [LocallyOfFinitePresentation t] (h : s = t)
    (hf : ((s.smoothLocus : Set X)ᶜ).Finite) : ((t.smoothLocus : Set X)ᶜ).Finite := by
  subst t
  exact hf

variable [NumberField K] [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t]

/-- Construct both the complex node, including its actual closed immersion,
and the smooth model on it. Flat surjectivity preserves the lower bound,
whereas the closed immersion supplies the upper bound and the component. -/
theorem node_or_obstruction (ρ : K →+* ℂ) (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2)
    {Z : Scheme.{0}} {z : Z ⟶ Sp K} {a : Z ⟶ D.U} (e : z ≫ b = a ≫ D.p)
    [IsClosedImmersion (pullback.lift z a e)] [AlgebraicGeometry.IsReduced Z]
    (hz : topologicalKrullDim Z = 2) (A : AtlasAction D a z) :
    HasAtlasCertificate D a z ∨ SheetObstruction D J P.u := by
  by_cases ok : HasAtlasCertificate D a z
  · exact Or.inl ok
  right
  have := node_isAffineHom e
  have := node_locallyOfFiniteType e
  have fin := Split52.node_finite_at_place ρ P hn hd e
  let u := pullback.fst z (Sp.map ρ)
  let π := pullback.snd z (Sp.map ρ)
  have sz := IsPullback.of_hasPullback z (Sp.map ρ)
  have := node_isReduced_baseChange e sz
  have : IsSFT π := {}
  have ec : π ≫ Sp.map ρ ≫ b = (u ≫ a) ≫ D.p := by
    rw [← Category.assoc,← sz.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sz ec
  let j := pullback.lift π (u ≫ a) ec ≫ P.base.isoPullback.inv
  have hj : IsClosedImmersion j := by unfold j; infer_instance
  obtain ⟨l,hl⟩ := AtlasReduction.exists_lift j
  have : IsClosedImmersion (l ≫ AtlasReduction.ι R.U) := by rw [hl]; exact hj
  have := IsClosedImmersion.of_comp l (AtlasReduction.ι R.U)
  have hπ : l ≫ J.reduced.obj.π = π := by
    change l ≫ AtlasReduction.ι R.U ≫ J.base = π
    rw [← Category.assoc,hl]
    unfold j
    rw [Category.assoc,P.base.isoPullback_inv_fst,pullback.lift_fst]
  have ha : l ≫ AtlasReduction.ι R.U ≫ P.u = u ≫ a := by
    rw [← Category.assoc,hl]
    unfold j
    rw [Category.assoc,P.base.isoPullback_inv_snd,pullback.lift_snd]
  have hf : (closedPoints Z \ (z.smoothLocus : Set Z)).Finite := fin.subset (fun _ h ↦ h.2)
  obtain ⟨M,p,proj,sur,iso,dense,sm,qc,get⟩ :=
    reduce_to_smooth_sheet e hf sz (A.baseChange_equivariant sz)
  have : Surjective u := MorphismProperty.of_isPullback (P := @Surjective) sz.flip (field_fpqc ρ).2.1
  have : Flat u := MorphismProperty.of_isPullback (P := @Flat) sz.flip (field_fpqc ρ).2.2
  have hr := (AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite.trans hd
  have hx : topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) = 2 := by
    exact le_antisymm (l.dim_le_of_locallyQuasiFinite.trans hr)
      (hz ▸ dim_le_of_flat_surjective u : 2 ≤ topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}))
  refine ⟨_,π,inferInstance,inferInstance,l,inferInstance,hπ,_,ha,A.baseChange sz,
    hx,surface_component l hr hx,?_,M,p,proj,sur,iso,dense,sm,qc,fun h ↦ ok (get h)⟩
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have hf' := (Normal51.node_isolated J.reduced.obj.π l hn
    ((AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite.trans hd)).1
  exact finite_bad_transfer hπ hf'

/-- A failure with the original period assumptions forces both obstructions. -/
theorem certificates_or_obstruction [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J) (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J) :
    CertificateCondition D b ∨ RamifiedCurve J ∧ SheetObstruction D J P.u := by
  rcases certificates_or_ramified ρ P hn hd hp with ok | bad
  · exact Or.inl ok
  by_cases no : SheetObstruction D J P.u
  · exact Or.inr ⟨bad,no⟩
  left
  apply (condition_iff_surface ρ P hn hd hp).mpr
  intro _ Z z a e _ _ A _ hz _
  exact (node_or_obstruction ρ P hn hd e hz A).resolve_right no

#print axioms node_or_obstruction
#print axioms certificates_or_obstruction
end Positive.Whole.Component52
end
