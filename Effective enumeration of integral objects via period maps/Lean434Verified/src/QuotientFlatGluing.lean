import QuotientVariation
import PureFrameDescent

/-! # Gluing actual flat frames on the quotient window

The charts may have different algebraic refinements and different local sections
of the descended cover.  First compare the two real frames in a common fibre,
then identify the effective variations with the same polarized local system.
-/
noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Hodge.PeriodTransport
open scoped TensorProduct
open Q478.Hodge.HodgeGrading Q478.Twelve.CentralPolarization
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec ImmersedPatch.immersed
  FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et FinitePatch.sm FinitePatch.qp
  FinitePatch.fin FinitePatch.irr FinitePatch.aff FinitePatch.smT FinitePatch.affT
  FinitePatch.Shrink.baseOpen FinitePatch.Shrink.chartOpen
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}

open Q478.Cover
open Q478.Twelve Q478.Twelve.PolarizedFrames PureFrameDescent
namespace SelectedFrame
attribute [local instance] Restriction.top
variable {F : SelectedFrame G H L f P}
local notation "N" => Commutant (J := J) G H F.A F.q F.i₀

namespace Restriction
variable (r : F.Restriction) {x y : P.O.ratPt}

/-- Change from the first actual frame to the second over a common base point.
Neither lift is required to be in the distinguished component. -/
def frameChange (u v : r.v ⁻¹' {x}) : N ≃ₗ[ℝ] N :=
  (r.toAnchor v)⁻¹ * r.toAnchor u

/-- Compute the change in *any* atlas fibre, not merely at the chosen anchor. -/
theorem frameChange_spec (a : F.B.base ⁻¹' {x}) (u v : r.v ⁻¹' {x}) :
    retDeck F.C.Z (r.frameChange u v) (r.comparison.over a u).val =
      (r.comparison.over a v).val := by
  have h₀ : retDeck F.C.Z (r.frameChange u v) (r.comparison.over (r.anchor x) u).val =
      (r.comparison.over (r.anchor x) v).val := by
    rw [frameChange,F.C.deck.mul,r.toAnchor_spec,← r.toAnchor_spec v,
      ← F.C.deck.mul,inv_mul_cancel,F.C.deck.one]
  obtain ⟨i,hs,ht⟩ := F.B.overlap (r.anchor x).val a.val
    ((r.anchor x).property.trans a.property.symm)
  have ha (w : r.v ⁻¹' {x}) : F.C.act i (r.comparison.over (r.anchor x) w).val =
      (r.comparison.over a w).val :=
    r.comparison.arrow _ _ i hs ht w.val (w.property.trans (r.anchor x).property.symm)
      (w.property.trans a.property.symm)
  rw [← ha u,← ha v,← F.C.equivariant i _ _
    ((r.comparison.over (r.anchor x) u).property.trans hs.symm),h₀]

theorem frameChange_complex (u v : r.v ⁻¹' {x}) :
    LinearEquiv.baseChange ℝ ℂ N N (r.frameChange u v) = (r.coord u).trans (r.coord v).symm := by
  rw [frameChange,LinearEquiv.baseChange_mul,LinearEquiv.baseChange_inv]; rfl

/-- Transport both frames along the same path: the real transition is unchanged. -/
theorem frameChange_transport (γ : Path.Homotopic.Quotient x y) (u v : r.v ⁻¹' {x}) :
    r.frameChange (r.hv.monodromy γ u) (r.hv.monodromy γ v) = r.frameChange u v := by
  rw [frameChange,r.toAnchor_transport,r.toAnchor_transport,mul_inv_rev,mul_assoc,
    inv_mul_cancel_left,frameChange]

theorem frameChange_comp (u v w : r.v ⁻¹' {x}) :
    (r.frameChange u v).trans (r.frameChange v w) = r.frameChange u w := by
  rw [← LinearEquiv.mul_eq_trans,frameChange,frameChange,frameChange,mul_assoc,
    ← mul_assoc (r.toAnchor v),mul_inv_cancel,one_mul]

section Families
variable {X : Type} [TopologicalSpace X] {p : X → P.O.ratPt}
    {σ τ : X → r.V} (hσ : Continuous σ) (hτ : Continuous τ)
    (u : ∀ t, r.v (σ t) = p t) (v : ∀ t, r.v (τ t) = p t)
include hσ hτ

/-- On a family with an atlas lift, compare two continuous lifts in the
original covering by local injectivity at their common image. -/
private theorem frameChange_above {a : X → P.T.ratPt} (ha : Continuous a)
    (e : ∀ t, F.B.base (a t) = p t) :
    IsLocallyConstant (fun t ↦ r.frameChange ⟨σ t,u t⟩ ⟨τ t,v t⟩) := by
  let A (t : X) : F.B.base ⁻¹' {p t} := ⟨a t,e t⟩
  let Z (t : X) := (r.comparison.over (A t) ⟨σ t,u t⟩).val
  let W (t : X) := (r.comparison.over (A t) ⟨τ t,v t⟩).val
  have cZ : Continuous Z := r.comparison.cont.comp
    ((ha.prodMk hσ).subtype_mk fun t ↦ (u t).trans (e t).symm)
  have cW : Continuous W := r.comparison.cont.comp
    ((ha.prodMk hτ).subtype_mk fun t ↦ (v t).trans (e t).symm)
  let d (t : X) := r.frameChange ⟨σ t,u t⟩ ⟨τ t,v t⟩
  have hd (t : X) : retDeck F.C.Z (d t) (Z t) = W t := r.frameChange_spec (A t) _ _
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  obtain ⟨b,hb,hf⟩ := F.C.covering.isLocalHomeomorph (W t)
  have ht : retDeck F.C.Z (d t) (Z t) ∈ b.source := by rw [hd]; exact hb
  filter_upwards [cW.continuousAt.eventually (b.open_source.eventually_mem hb),
    ((F.C.deck.cont (d t)).comp cZ).continuousAt.eventually (b.open_source.eventually_mem ht)]
    with t' hW hZ
  apply F.C.deck.free (Z t')
  change retDeck F.C.Z (d t') (Z t') = retDeck F.C.Z (d t) (Z t')
  rw [hd]
  apply b.injOn hW hZ
  rw [← hf,← hd t',Function.comp_apply,F.C.deck.proj,F.C.deck.proj]

/-- Real changes of frame are locally constant on arbitrary continuous
families in the fibre product of the descended cover with itself. -/
theorem frameChange_locallyConstant :
    IsLocallyConstant (fun t ↦ r.frameChange ⟨σ t,u t⟩ ⟨τ t,v t⟩) := by
  have cp : Continuous p := (funext u : r.v ∘ σ = p) ▸ r.hv.continuous.comp hσ
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  obtain ⟨a,ha⟩ := F.B.onto (p t)
  obtain ⟨e,he,hf⟩ := F.B.etale a
  let U := p ⁻¹' e.target
  have ho : IsOpen U := e.open_target.preimage cp
  have ht : t ∈ U := by change p t ∈ e.target; rw [← ha,hf]; exact e.map_source he
  let j : U → X := Subtype.val
  have cj : Continuous j := continuous_subtype_val
  have ce : Continuous (fun z : U ↦ e.symm (p (j z))) :=
    e.continuousOn_symm.comp_continuous (cp.comp cj) (fun z ↦ z.property)
  have he' (z : U) : F.B.base (e.symm (p (j z))) = p (j z) := by
    rw [hf]; exact e.right_inv z.property
  have hc := r.frameChange_above (p := p ∘ j) (hσ.comp cj) (hτ.comp cj)
    (fun z ↦ u (j z)) (fun z ↦ v (j z)) ce he'
  rw [← show Filter.map j (𝓝 (⟨t,ht⟩ : U)) = 𝓝 t from
    ho.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨t,ht⟩,Filter.eventually_map]
  exact hc.eventually_eq ⟨t,ht⟩

end Families

variable {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

/-- Effective grading on the fibres of `complexLocalSystem` over the quotient itself. -/
def globalGrading (x : P.O.ratPt) :=
  PureFrameTate.effective F.C h (r.chains.atPt (F.B.obj (r.anchor x).val))

theorem global_polarized (x : P.O.ratPt) :
    Polarizes (PureFrameTate.pairing F.C b r.b) (r.globalGrading h x) := by
  rw [PureFrameTate.route F.C h (r.chains.reach (F.B.obj (r.anchor x).val))]
  exact PureFrameTate.polarized F.C h _

include h in
theorem parallel_isometry (γ : Path.Homotopic.Quotient x y) (v w : ℂ ⊗[ℝ] N) :
    PureFrameTate.pairing F.C b r.b (r.parallelC γ v) (r.parallelC γ w) =
      PureFrameTate.pairing F.C b r.b v w :=
  PureFrameTate.loop_isometry F.C h r.b (r.label γ) v w

/-- Match the graded fibre and the signed pairing at an arbitrary lift with
those on the quotient. The latter form is independent of the base point. -/
theorem coord_matches (u : r.v ⁻¹' {x}) :
    Matches (r.coord u) (effectiveOnRestriction F h r u.val) (r.globalGrading h x)
      (formOnRestriction F r b u.val) (PureFrameTate.pairing F.C b r.b) := by
  have hd := deck_matches F.C h (r.toAnchor u) (r.comparison.over (r.anchor x) u).val
  rw [r.toAnchor_spec] at hd
  have hu := u.property.trans (r.anchor x).property.symm
  rw [restriction_effective_at F h r _ _ hu,restriction_form_at F h r _ _ hu,
    PureFrameTate.route F.C h (r.chains.reach (F.B.obj (r.anchor x).val))]
  exact hd

theorem frameChange_matches (u v : r.v ⁻¹' {x}) :
    Matches (LinearEquiv.baseChange ℝ ℂ N N (r.frameChange u v))
      (effectiveOnRestriction F h r u.val) (effectiveOnRestriction F h r v.val)
      (formOnRestriction F r b u.val) (formOnRestriction F r b v.val) := by
  rw [r.frameChange_complex]
  exact (r.coord_matches h u).trans (r.coord_matches h v).symm

theorem toAnchor_eq {w : r.V} (hx : r.v w = x) (hy : r.v w = y) :
    r.toAnchor ⟨w,hx⟩ = r.toAnchor ⟨w,hy⟩ := by
  subst x y
  rfl

theorem coord_eq {w : r.V} (hx : r.v w = x) (hy : r.v w = y) :
    r.coord ⟨w,hx⟩ = r.coord ⟨w,hy⟩ :=
  congrArg (LinearEquiv.baseChange ℝ ℂ N N) (r.toAnchor_eq hx hy)

end Restriction

namespace FlatSheet
variable {K K' : P.Shrink} {r : F.Restriction} (T : F.FlatSheet K r)
    (b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V)

/-- The branch in its actual lift has one and the same linear marking. -/
theorem identify_eq (o z : T.D.c.target) :
    PureFrameTate.identify T.D.i F.C b (T.Z o) = PureFrameTate.identify T.D.i F.C b (T.Z z) := by
  unfold PureFrameTate.identify PureFrameGrading.coord
  rw [T.constant o z]

/-- Parallel coordinates from the analytic flag model to the complex local system. -/
def globalCoordinate (z : T.D.c.target) :=
  (PureFrameTate.identify T.D.i F.C b (T.Z z)).trans (r.coord ⟨T.σ z,T.sec z⟩)

theorem globalCoordinate_eq (o z : T.D.c.target) :
    T.globalCoordinate b z =
      (PureFrameTate.identify T.D.i F.C b (T.Z o)).trans (r.coord ⟨T.σ z,T.sec z⟩) := by
  rw [T.identify_eq b o z]; rfl

/-- Parallel transport along every path in the sheet is the transport of the
original quotient local system, not a separately specified flat connection. -/
theorem coordinate_parallel {z w : T.D.c.target} (p : Path z w) :
    T.globalCoordinate b w = (T.globalCoordinate b z).trans
      (r.parallelC (.mk (p.map ((K.j.continuous_pt _).comp continuous_subtype_val)))) := by
  let δ := p.map ((K.j.continuous_pt _).comp continuous_subtype_val)
  let γ : Path.Homotopic.Quotient (K.j.pt z.val) (K.j.pt w.val) := .mk δ
  let u : r.v ⁻¹' {K.j.pt z.val} := ⟨T.σ z,T.sec z⟩
  let v : r.v ⁻¹' {K.j.pt w.val} := ⟨T.σ w,T.sec w⟩
  have hm : r.hv.monodromy γ u = v := by
    apply r.hv.monodromy_eq_of_map_eq (.mk (p.map T.cont))
    exact congrArg Path.Homotopic.Quotient.mk (show (p.map T.cont).map r.hv.continuous =
      δ.cast u.property v.property from Path.ext (funext fun t ↦ T.sec (p t)))
  have hc := r.coord_transport γ u
  rw [hm] at hc
  rw [T.globalCoordinate_eq b z w]
  apply LinearEquiv.ext
  intro t
  exact DFunLike.congr_fun hc (PureFrameTate.identify T.D.i F.C b (T.Z z) t)

section Hodge
variable {b} (h : PureFrameGrading.Compatible b G F.A F.q)

/-- The marked flag is exactly the graded polarized fibre over the quotient
point. `Matches` also identifies all projectors and the degree operator. -/
theorem global_matches (z : T.D.c.target) :
    Matches (T.globalCoordinate b z) (HodgeAdapter.grading (T.D.flags h z.val))
      (r.globalGrading h (K.j.pt z.val)) (PureFrameTate.modelAt h T.D.i ⟨T.D.i,F.mem _⟩).h
      (PureFrameTate.pairing F.C b r.b) := by
  have m := frame_matches F.C h T.D.i ⟨T.D.i,F.mem _⟩ _ (T.D.mem z.property) (T.Z z) (T.proj_Z z)
  have n := r.coord_matches h (x := K.j.pt z.val) ⟨T.σ z,T.sec z⟩
  have hu := (T.sec z).trans (T.D.base z.property).symm
  rw [restriction_effective_at F h r _ _ hu,restriction_form_at F h r _ _ hu] at n
  exact m.trans n

/-- The flag filtration is the pullback of the global filtration and the
model form is the pullback of the *fixed* Tate-signed polarization. -/
theorem global_variation (z : T.D.c.target) :
    let a := T.globalCoordinate b z
    (∀ p, (T.D.flags h z.val).fil p =
      ((r.globalGrading h (K.j.pt z.val)).step p).comap a.toLinearMap) ∧
    (∀ v w, (PureFrameTate.modelAt h T.D.i ⟨T.D.i,F.mem _⟩).h v w =
      PureFrameTate.pairing F.C b r.b (a v) (a w)) := by
  have m := T.global_matches h z
  refine ⟨fun p ↦ ?_,fun v w ↦ (m.pair v w).symm⟩
  rw [← HodgeAdapter.grading_step]
  exact Submodule.ext fun v ↦ (m.step p v).symm

end Hodge

variable (E : F.FlatSheet K' r)

/-- The actual real transition in the descended cover, for independently
chosen flat sections over possibly different algebraic refinements. -/
def overlapChange (z : T.D.c.target) (w : E.D.c.target) (e : K.j.pt z.val = K'.j.pt w.val) :
    N ≃ₗ[ℝ] N :=
  r.frameChange ⟨T.σ z,T.sec z⟩ ⟨E.σ w,(E.sec w).trans e.symm⟩

theorem overlapChange_locallyConstant {X : Type} [TopologicalSpace X]
    {a : X → T.D.c.target} {a' : X → E.D.c.target}
    (ha : Continuous a) (ha' : Continuous a')
    (e : ∀ t, K.j.pt (a t).val = K'.j.pt (a' t).val) :
    IsLocallyConstant (fun t ↦ T.overlapChange E (a t) (a' t) (e t)) :=
  r.frameChange_locallyConstant (p := fun t ↦ K.j.pt (a t).val) (T.cont.comp ha) (E.cont.comp ha')
    (fun t ↦ T.sec (a t)) (fun t ↦ (E.sec (a' t)).trans (e t).symm)

@[simp] theorem overlapChange_self (z : T.D.c.target) : T.overlapChange T z z rfl = 1 :=
  inv_mul_cancel _

/-- The cocycle law holds already for the real maps, prior to complexification. -/
theorem overlapChange_comp {K'' : P.Shrink} (A : F.FlatSheet K'' r)
    (z : T.D.c.target) (w : E.D.c.target) (u : A.D.c.target)
    (e : K.j.pt z.val = K'.j.pt w.val) (e' : K'.j.pt w.val = K''.j.pt u.val) :
    (T.overlapChange E z w e).trans (E.overlapChange A w u e') =
      T.overlapChange A z u (e.trans e') := by
  have hc := r.frameChange_comp (x := K.j.pt z.val) ⟨T.σ z,T.sec z⟩
    ⟨E.σ w,(E.sec w).trans e.symm⟩ ⟨A.σ u,(A.sec u).trans (e.trans e').symm⟩
  unfold overlapChange Restriction.frameChange
  rw [r.toAnchor_eq (E.sec w) ((E.sec w).trans e.symm),
    r.toAnchor_eq ((A.sec u).trans e'.symm) ((A.sec u).trans (e.trans e').symm)]
  exact hc

section Hodge
variable {b} (h : PureFrameGrading.Compatible b G F.A F.q)

include h in
theorem flat_form (o z : T.D.c.target) :
    formOnRestriction F r b (T.σ z) = formOnRestriction F r b (T.σ o) :=
  congrArg (PureFrameTate.twistForm (PureFrameTate.width M)) (T.pairing_eq h o z)

/-- The genuine change compares the varying Hodge pieces and the two
constant forms. The reference points need not lie on the overlap. -/
theorem overlapChange_matches (o : T.D.c.target) (o' : E.D.c.target)
    (z : T.D.c.target) (w : E.D.c.target) (e : K.j.pt z.val = K'.j.pt w.val) :
    Matches (LinearEquiv.baseChange ℝ ℂ N N (T.overlapChange E z w e))
      (effectiveOnRestriction F h r (T.σ z)) (effectiveOnRestriction F h r (E.σ w))
      (formOnRestriction F r b (T.σ o)) (formOnRestriction F r b (E.σ o')) := by
  rw [T.flat_form h z o,E.flat_form h w o']
  exact r.frameChange_matches h ⟨T.σ z,T.sec z⟩ ⟨E.σ w,(E.sec w).trans e.symm⟩

end Hodge

/-- Exact factorization of the original chart transition: read the first
flat lift, complexify the real change of frame, then undo the second lift. -/
theorem transition_factorization (o : T.D.c.target) (o' : E.D.c.target)
    (z : T.D.c.target) (w : E.D.c.target) (e : K.j.pt z.val = K'.j.pt w.val) :
    T.D.transition b E.D z.property w.property e =
      ((PureFrameTate.identify T.D.i F.C b (T.Z o)).trans
        (LinearEquiv.baseChange ℝ ℂ N N (T.overlapChange E z w e))).trans
          (PureFrameTate.identify E.D.i F.C b (E.Z o')).symm := by
  let hy := (E.sec w).trans e.symm
  have hd : retDeck F.C.Z (T.overlapChange E z w e) (T.Z z) =
      T.D.frame r.comparison z.val z.property (E.σ w) hy :=
    r.frameChange_spec ⟨T.D.up z.val,T.D.base z.property⟩ ⟨T.σ z,T.sec z⟩ ⟨E.σ w,hy⟩
  rw [T.identify_eq b o z,E.identify_eq b o' w,
    T.D.transition_frame b E.D r.comparison z.property w.property hy (E.sec w),← hd]
  apply LinearEquiv.ext
  intro t
  rw [LinearEquiv.trans_apply,identify_deck]
  rfl

/-- The original analytic transition is precisely the change between
parallel coordinates on the single quotient local system. -/
theorem transition_global (z : T.D.c.target) (w : E.D.c.target)
    (e : K.j.pt z.val = K'.j.pt w.val) :
    T.D.transition b E.D z.property w.property e =
      (T.globalCoordinate b z).trans (E.globalCoordinate b w).symm := by
  rw [T.transition_factorization b E z w z w e,overlapChange,r.frameChange_complex,
    r.coord_eq ((E.sec w).trans e.symm) (E.sec w)]
  rfl

theorem coordinate_glue (z : T.D.c.target) (w : E.D.c.target)
    (e : K.j.pt z.val = K'.j.pt w.val) :
    (T.D.transition b E.D z.property w.property e).trans (E.globalCoordinate b w) =
      T.globalCoordinate b z := by
  rw [T.transition_global b E z w e]
  apply LinearEquiv.ext
  intro t
  exact (E.globalCoordinate b w).apply_symm_apply _

/-- No choice of base point in an intersection is needed. On the actual
fibre product both the real transition and the induced chart transition
are locally constant, and the former identifies the graded paired fibres. -/
theorem gluing {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (o : T.D.c.target) (o' : E.D.c.target) :
    let X := {p : ↥T.D.c.target × ↥E.D.c.target // K.j.pt p.1.val = K'.j.pt p.2.val}
    let d := fun p : X ↦ T.overlapChange E p.val.1 p.val.2 p.property
    IsLocallyConstant d ∧
    IsLocallyConstant (fun p : X ↦ (T.globalCoordinate b p.val.1).trans
      (E.globalCoordinate b p.val.2).symm) ∧
    ∀ p : X, Matches (LinearEquiv.baseChange ℝ ℂ N N (d p))
      (effectiveOnRestriction F h r (T.σ p.val.1)) (effectiveOnRestriction F h r (E.σ p.val.2))
      (formOnRestriction F r b (T.σ o)) (formOnRestriction F r b (E.σ o')) := by
  intro X d
  have hc : IsLocallyConstant d := T.overlapChange_locallyConstant E
    continuous_subtype_val.fst continuous_subtype_val.snd (fun p : X ↦ p.property)
  refine ⟨hc,?_,fun p ↦ T.overlapChange_matches E h o o' _ _ p.property⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  filter_upwards [hc.eventually_eq p] with q he
  rw [← T.transition_global b E _ _ q.property,← T.transition_global b E _ _ p.property,
    T.transition_factorization b E o o' _ _ q.property,
    T.transition_factorization b E o o' _ _ p.property]
  unfold d at he
  rw [he]

end FlatSheet
end SelectedFrame
end Positive.Active
end

#print axioms Positive.Active.SelectedFrame.Restriction.frameChange
#print axioms Positive.Active.SelectedFrame.Restriction.frameChange_spec
#print axioms Positive.Active.SelectedFrame.Restriction.frameChange_complex
#print axioms Positive.Active.SelectedFrame.Restriction.frameChange_transport
#print axioms Positive.Active.SelectedFrame.Restriction.frameChange_comp
#print axioms Positive.Active.SelectedFrame.Restriction.frameChange_locallyConstant
#print axioms Positive.Active.SelectedFrame.Restriction.globalGrading
#print axioms Positive.Active.SelectedFrame.Restriction.global_polarized
#print axioms Positive.Active.SelectedFrame.Restriction.parallel_isometry
#print axioms Positive.Active.SelectedFrame.Restriction.coord_matches
#print axioms Positive.Active.SelectedFrame.Restriction.frameChange_matches
#print axioms Positive.Active.SelectedFrame.Restriction.toAnchor_eq
#print axioms Positive.Active.SelectedFrame.Restriction.coord_eq
#print axioms Positive.Active.SelectedFrame.FlatSheet.identify_eq
#print axioms Positive.Active.SelectedFrame.FlatSheet.globalCoordinate
#print axioms Positive.Active.SelectedFrame.FlatSheet.globalCoordinate_eq
#print axioms Positive.Active.SelectedFrame.FlatSheet.coordinate_parallel
#print axioms Positive.Active.SelectedFrame.FlatSheet.global_matches
#print axioms Positive.Active.SelectedFrame.FlatSheet.global_variation
#print axioms Positive.Active.SelectedFrame.FlatSheet.overlapChange
#print axioms Positive.Active.SelectedFrame.FlatSheet.overlapChange_locallyConstant
#print axioms Positive.Active.SelectedFrame.FlatSheet.overlapChange_self
#print axioms Positive.Active.SelectedFrame.FlatSheet.overlapChange_comp
#print axioms Positive.Active.SelectedFrame.FlatSheet.flat_form
#print axioms Positive.Active.SelectedFrame.FlatSheet.overlapChange_matches
#print axioms Positive.Active.SelectedFrame.FlatSheet.transition_factorization
#print axioms Positive.Active.SelectedFrame.FlatSheet.transition_global
#print axioms Positive.Active.SelectedFrame.FlatSheet.coordinate_glue
#print axioms Positive.Active.SelectedFrame.FlatSheet.gluing
