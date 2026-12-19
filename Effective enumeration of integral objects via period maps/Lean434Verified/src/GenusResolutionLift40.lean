import GenusKltDescent40
import SevenJointNormal

/-! # §6.1: separation on the finite locus and the concrete §7 discrepancy test

This file distinguishes the strict log discrepancy calculation for the explicit
complex quotient in §7 from a comparison theorem for arbitrary singularities.
For that particular blowdown the strict test excludes detector collisions in
all codimensions. The unresolved finite quotient also shows why a bound on the
codimension of the branch locus by itself would not suffice.
-/

open Set AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Vojta.Geometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

namespace Positive.TheoremSix.KltDescent

variable {X Y A : Scheme.{0}} {K : Type} [Field K]

/-- Over *any* open on which the modification is finite the normalization
separates field-valued points, even for a non-étale finite detector. -/
theorem detector_inj_on_finite_open (p : Y ⟶ X) [IsProper p] (e : A ⟶ Y) [IsFinite e]
    (U : X.Opens) [IsFinite (p ∣_ U)] {z z' : A.pt K}
    (hz : ((e ≫ p).pt z).support ∈ U)
    (hit : (e ≫ p).toNormalization.pt z' = (e ≫ p).toNormalization.pt z) : z' = z := by
  let g := e ≫ p
  have sq := (IsPullback.of_hasPullback e (p ⁻¹ᵁ U).ι).paste_vert
    (isPullback_morphismRestrict p U).flip
  have : IsFinite (pullback.snd g U.ι) := by
    unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  obtain ⟨a,ha⟩ : g.pt z ∈ range (U.ι.pt : U.toScheme.pt K → X.pt K) := by
    rw [U.ι.range_pt_support,U.range_ι]; exact hz
  have hj : a.hom ≫ U.ι = (g.toNormalization.pt z).hom ≫ g.fromNormalization := by
    change (U.ι.pt a).hom = (g.fromNormalization.pt (g.toNormalization.pt z)).hom
    rw [ha,← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]
  apply Scheme.pt.ext
  exact (KltGerm.unique_generic g _ _ hj).unique (congrArg Scheme.pt.hom hit) rfl

section ComplexCone
open Q478.TheoremSeven Q478.Cone.QuotientModel
open Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre (D)
local instance coneProper : IsProper Index.f := Glue.proper_blowdown

/-- For the actual §7 blowdown no comparison of fundamental groups is
needed: positivity at every prime over the point places it off the vertex.
The quantification over proper normal models is not a smoothness hypothesis. -/
theorem cone_detector_inj_of_log_discrepancy (e : A ⟶ Index.Y) [IsFinite e]
    {z z' : A.pt K}
    (hk : ∀ {W : Scheme.{0}} (q : W ⟶ Sp D) [IsProper q]
      (hb : Scheme.BirationalOver q (𝟙 (Sp D))) (hn : nnNormal W)
      (a : W) (ha : Order.coheight a = 1), q a ⤳ ((e ≫ Index.f).pt z).support →
        0 < normalLogDiscrepancy q hb hn a ha)
    (hit : (e ≫ Index.f).toNormalization.pt z' = (e ≫ Index.f).toNormalization.pt z) :
    z' = z := by
  have hx : ((e ≫ Index.f).pt z).support ∉ normalNonKlt := fun h ↦ h hk
  rw [normal_non_klt_locus.2.1,cone_vertex_range] at hx
  have := Glue.isIso_away
  exact detector_inj_on_finite_open Index.f e Glue.away hx hit

/-- A nonidentity deck transformation colliding on the normalization forces
an actual prime of log discrepancy zero with centre containing the point.
This conclusion concerns the explicit complex threefold only. -/
theorem cone_collision_zero_prime (e : A ⟶ Index.Y) [IsFinite e] [Etale e]
    [ConnectedSpace A] (d : End A) (de : d ≫ e = e) (ne : d ≠ 1) (z : A.pt ℂ)
    (hit : (e ≫ Index.f).toNormalization.pt (d.pt z) = (e ≫ Index.f).toNormalization.pt z) :
    Index.f Exceptional.η ⤳ ((e ≫ Index.f).pt z).support ∧
      normalLogDiscrepancy Index.f Glue.birational_blowdown resolution_nnNormal
        Exceptional.η Exceptional.coheight_eta = 0 := by
  refine ⟨(Exceptional.centre_iff _).mpr ?_, normal_exceptional_sharp.1⟩
  intro hr
  exact ne (KltLocalFixed.deck_eq_one_of_fixed e d de z
    (cone_detector_inj_of_log_discrepancy e ((regular_iff_klt_normal _).mp hr) hit))

/-- Even étaleness in **two** codimensions does not propagate formally to
the entire normal base. This is the *unresolved* map, not a counterexample
for klt points or an identification with an arbitrary detector. -/
theorem cone_quasiEtale_obstruction :
    nnNormal (Sp D) ∧ IsFinite complexQuotient ∧ Surjective complexQuotient ∧
    (∀ t, Order.coheight t ≤ 2 → complexQuotient.EtaleAt t) ∧
    ∃ t, Order.coheight t = 3 ∧ Order.coheight (complexQuotient t) = 3 ∧
      complexQuotient t ∈ normalNonKlt ∧ ¬ complexQuotient.EtaleAt t := by
  obtain ⟨t,ht⟩ := complexQuotient_surjective.1 ComplexFibre.branchPoint.val.support
  refine ⟨quotient_nnNormal,complexQuotient_finite,complexQuotient_surjective,
    complexQuotient_etale,t,complexQuotient_branch_codimension t ht,?_,?_,
    fun h ↦ (complexQuotient_etale_iff t).mp h ht⟩
  · rw [ht]; exact quarter_singularity.2.1
  · rw [ht]; exact quarter_singularity.1

end ComplexCone
end Positive.TheoremSix.KltDescent
