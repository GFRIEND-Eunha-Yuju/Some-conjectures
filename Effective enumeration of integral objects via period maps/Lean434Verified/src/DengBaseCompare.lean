import DengBaseLine

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 160000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)

/-! # Base change of the marked Griffiths determinant on the original open

No immersivity of the sheet is needed. We read the very same frame of the
restriction in the resolved marking and on an arbitrary base sheet. -/
namespace ResolvedPluckerChart
variable {r h D} (I K : r.ResolvedPluckerChart h D)
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => chartSpace G b F.A F.q F.i₀
local notation "w" => D.w.pt
variable (U T : F.GriffithsPatch P.wholeRefinement) {t : D.C.ratPt}
omit [IsOpenImmersion j.hom]

def readBase (hi : w t ∈ I.W) (hu : (D.v ≫ π).pt t ∈ U.D.c.target) : F.C.Z.TotalSpace :=
  U.D.frame r.comparison ((D.v ≫ π).pt t) hu (I.patch.frame t) (I.patch.covers hi)

theorem readBase_proj (hi : w t ∈ I.W) (hu : (D.v ≫ π).pt t ∈ U.D.c.target) :
    F.C.Z.proj (I.readBase U hi hu) = U.D.atlas ((D.v ≫ π).pt t) :=
  U.D.frame_proj r.comparison hu (I.patch.covers hi)

def fromBase (hi : w t ∈ I.W) (hu : (D.v ≫ π).pt t ∈ U.D.c.target) :=
  identify U.D.i F.C b (I.readBase U hi hu)

theorem base_effective (hi : w t ∈ I.W) (hu : (D.v ≫ π).pt t ∈ U.D.c.target) :
    (∀ k, (U.D.flags h ((D.v ≫ π).pt t)).fil k =
      r.markedFil h (I.fromBase U hi hu) (I.patch.frame t) k) ∧
    (∀ u v, (modelAt h U.D.i ⟨U.D.i,F.mem _⟩).h u v =
      r.markedPairing b (I.patch.frame t) (I.fromBase U hi hu u) (I.fromBase U hi hu v)) := by
  let q := I.readBase U hi hu
  have eq : F.C.Z.proj q = U.D.atlas ((D.v ≫ π).pt t) := I.readBase_proj U hi hu
  have hm : F.C.Z.proj q ∈ F.A U.D.i := eq.symm ▸ U.D.mem hu
  have es : sheet U.D.i F.C q (U.D.atlas ((D.v ≫ π).pt t)) = q := by
    rw [← eq]; exact sheet_self U.D.i F.C q hm
  have hs := on_sheet h U.D.i ⟨U.D.i,F.mem _⟩ F.C q (U.D.mem hu)
  dsimp only at hs
  rw [es] at hs
  have eg : h.frameGrading F.C (r.representative (I.patch.frame t)) = h.frameGrading F.C q :=
    (r.at_sheet h U.D hu (I.patch.covers hi)).1
  have ep : PureFrameGrading.form b F.C (r.representative (I.patch.frame t)) =
      PureFrameGrading.form b F.C q := (r.at_sheet h U.D hu (I.patch.covers hi)).2
  unfold markedFil markedPairing effective PureFrameTate.pairing
  rw [eg,ep]
  exact hs

def toBase (hi : w t ∈ I.W) (hu : (D.v ≫ π).pt t ∈ U.D.c.target) : E₀ ≃ₗ[ℂ] chartSpace G b F.A F.q U.D.i :=
  I.coord.trans (I.fromBase U hi hu).symm

theorem toBase_preserves (hi : w t ∈ I.W) (hu : (D.v ≫ π).pt t ∈ U.D.c.target) :
    Carries (I.toBase U hi hu) (I.patch.flag (w t)) (U.D.flags h ((D.v ≫ π).pt t)) ∧
    ∀ u v, (modelAt h U.D.i ⟨U.D.i,F.mem _⟩).h (I.toBase U hi hu u) (I.toBase U hi hu v) =
      I.model.h u v := by
  constructor
  · intro k v
    rw [I.patch.filtration _ hi,(I.base_effective U hi hu).1 k]
    simp only [markedFil,Submodule.mem_comap,LinearEquiv.coe_coe,toBase,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  · intro u v
    rw [(I.base_effective U hi hu).2,model,r.markedModel_form,I.pairing_at hi]
    simp only [toBase,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

theorem toBase_trans_sheet (hi : w t ∈ I.W) (hu : (D.v ≫ π).pt t ∈ U.D.c.target) (ht : (D.v ≫ π).pt t ∈ T.D.c.target) :
    (I.toBase U hi hu).trans (U.D.transition b T.D hu ht rfl) = I.toBase T hi ht := by
  rw [U.D.transition_frame b T.D r.comparison hu ht (I.patch.covers hi) (I.patch.covers hi)]
  change (I.toBase U hi hu).trans ((I.fromBase U hi hu).trans (I.fromBase T hi ht).symm) = _
  ext v
  simp only [toBase,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

theorem change_trans_toBase (hi : w t ∈ I.W) (hk : w t ∈ K.W) (hu : (D.v ≫ π).pt t ∈ U.D.c.target) :
    (I.change K hi hk).trans (K.toBase U hk hu) = I.toBase U hi hu := by
  have hd : retDeck F.C.Z (r.frameChange (I.lift hi) (K.lift hk)) (I.readBase U hi hu) =
      K.readBase U hk hu := r.frameChange_spec ⟨U.D.up ((D.v ≫ π).pt t), U.D.base hu⟩ (I.lift hi) (K.lift hk)
  apply LinearEquiv.ext
  intro v
  apply (K.fromBase U hk hu).injective
  simp only [toBase,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,change,I.realChange_at K hi hk]
  unfold fromBase
  rw [← hd,PureFrameDescent.identify_deck,LinearEquiv.apply_symm_apply]

/-- Constancy uses the actual frame cover, not a claim that a flag determines a frame. -/
theorem toBase_germ (hi : w t ∈ I.W) (hu : (D.v ≫ π).pt t ∈ U.D.c.target) :
    ∀ᶠ x in 𝓝 t, ∀ (hx : w x ∈ I.W) (hy : (D.v ≫ π).pt x ∈ U.D.c.target),
      I.toBase U hx hy = I.toBase U hi hu := by
  have := ret_ratPt_locallyPathConnected D.C
  let O := w ⁻¹' I.W ∩ (D.v ≫ π).pt ⁻¹' U.D.c.target
  have ho : IsOpen O := (I.opened.preimage (D.w.continuous_pt _)).inter
    (U.D.c.open_target.preimage ((D.v ≫ π).continuous_pt _))
  let S := connectedComponentIn O t
  have hS : IsOpen S := ho.connectedComponentIn
  have hsub : S ⊆ O := connectedComponentIn_subset _ _
  have ht : t ∈ S := mem_connectedComponentIn (show t ∈ O from ⟨hi,hu⟩)
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have hs : S ⊆ w ⁻¹' I.W := fun _ hz => (hsub hz).1
  have cc := continuousOn_iff_continuous_domRestrict.mp (I.patch.cont.mono hs)
  have he := U.D.readFrame_eq r.comparison
    (((D.v ≫ π).continuous_pt _).comp (continuous_subtype_val (p := fun z => z ∈ S)))
    (fun x => (hsub x.property).2) cc (fun x => I.patch.covers (hs x.property))
  filter_upwards [hS.eventually_mem ht] with x hx
  intro hx' hy
  have e : Charts.readFrame F.C.F F.C.Z U.D.i (I.readBase U hx' hy) =
      Charts.readFrame F.C.F F.C.Z U.D.i (I.readBase U hi hu) := he ⟨x,hx⟩ ⟨t,ht⟩
  unfold toBase fromBase identify PureFrameGrading.coord
  rw [e]

theorem toBase_ranks (hi : w t ∈ I.domain) (hu : (D.v ≫ π).pt t ∈ U.domain h) :
    SameStepRanks I.baseFlag (U.D.flags h U.o.val) :=
  (I.toBase_preserves U hi.1 (U.in_sheet h hu)).1.centerRanks (I.in_graph hi) (U.in_graph h hu)

open scoped Classical in
def mixedFactor (x : D.C.ratPt) : ℂ :=
  if e : w x ∈ I.domain ∧ (D.v ≫ π).pt x ∈ U.domain h then
    markedDet (I.toBase U e.1.1 (U.in_sheet h e.2)) (I.toBase_ranks U e.1 e.2) (I.patch.flag (w x))
  else 0

theorem mixedFactor_eq (hi : w t ∈ I.domain) (hu : (D.v ≫ π).pt t ∈ U.domain h) :
    I.mixedFactor U t = markedDet (I.toBase U hi.1 (U.in_sheet h hu))
      (I.toBase_ranks U hi hu) (I.patch.flag (w t)) := dite_eq_left ⟨hi,hu⟩

theorem mixedFactor_ne (hi : w t ∈ I.domain) (hu : (D.v ≫ π).pt t ∈ U.domain h) :
    I.mixedFactor U t ≠ 0 := by
  rw [I.mixedFactor_eq U hi hu]
  exact markedDet_ne _ (I.toBase_preserves U hi.1 (U.in_sheet h hu)).1
    (I.in_graph hi) (U.in_graph h hu)

theorem mixedFactor_metric (hi : w t ∈ I.domain) (hu : (D.v ≫ π).pt t ∈ U.domain h) :
    I.metric (w t) = ‖I.mixedFactor U t‖ ^ 2 * U.metric h ((D.v ≫ π).pt t) := by
  rw [I.mixedFactor_eq U hi hu]
  have hp := I.toBase_preserves U hi.1 (U.in_sheet h hu)
  exact pluckerMetric_marked _ rfl hp.1 hp.2 (U.in_graph h hu)

theorem mixedFactor_sheet (hi : w t ∈ I.domain) (hu : (D.v ≫ π).pt t ∈ U.domain h)
    (ht : (D.v ≫ π).pt t ∈ T.domain h) :
    I.mixedFactor U t * U.factor T h hu ht rfl = I.mixedFactor T t := by
  rw [I.mixedFactor_eq U hi hu,I.mixedFactor_eq T hi ht]
  have hc := markedDet_comp (I.toBase_ranks U hi hu) (U.ranks T h hu ht rfl)
    (I.toBase_ranks T hi ht) rfl (I.toBase_preserves U hi.1 (U.in_sheet h hu)).1
    (U.carries T h hu ht rfl) (I.in_graph hi) (U.in_graph h hu) (T.in_graph h ht)
  exact hc.trans (congrArg (fun e => markedDet e (I.toBase_ranks T hi ht) (I.patch.flag (w t)))
    (I.toBase_trans_sheet U T hi.1 (U.in_sheet h hu) (T.in_sheet h ht)))

theorem factor_as_marked {p : D.Z.ratPt} (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.factor K p = markedDet (I.change K hi.1 hk.1) (I.ranks K hi hk) (I.patch.flag p) := by
  unfold factor markedDet
  rw [I.steps_eq]
  exact I.detProduct_eq K _ hi hk

theorem mixedFactor_resolved (hi : w t ∈ I.domain) (hk : w t ∈ K.domain)
    (hu : (D.v ≫ π).pt t ∈ U.domain h) :
    I.factor K (w t) * K.mixedFactor U t = I.mixedFactor U t := by
  rw [K.mixedFactor_eq U hk hu,I.mixedFactor_eq U hi hu,I.factor_as_marked K hi hk]
  have hc := markedDet_comp (I.ranks K hi hk) (K.toBase_ranks U hk hu) (I.toBase_ranks U hi hu)
    (I.steps_eq.trans K.steps_eq.symm) (I.preserves K hi.1 hk.1).1 (K.toBase_preserves U hk.1 (U.in_sheet h hu)).1
    (I.in_graph hi) (K.in_graph hk) (U.in_graph h hu)
  exact hc.trans (congrArg (fun e => markedDet e (I.toBase_ranks U hi hu) (I.patch.flag (w t)))
    (I.change_trans_toBase K U hi.1 hk.1 (U.in_sheet h hu)))

theorem hol_mixedFactor (hi : w t ∈ I.domain) (hu : (D.v ≫ π).pt t ∈ U.domain h) :
    HolAt (I.mixedFactor U) t := by
  have hc := ((hol_markedDet (I.toBase U hi.1 (U.in_sheet h hu)) (I.toBase_ranks U hi hu)
    (I.in_graph hi)).comp (I.patch.hol hi.1)).comp (D.w.regAt_pt t)
  apply hc.congr
  filter_upwards [(D.w.continuous_pt _).continuousAt.eventually (I.open_domain.eventually_mem hi),
    ((D.v ≫ π).continuous_pt _).continuousAt.eventually ((U.isOpen_domain h).eventually_mem hu),
    I.toBase_germ U hi.1 (U.in_sheet h hu)] with x hx hy e
  simp only [Function.comp_apply]
  exact (congrArg (fun z => markedDet z (I.toBase_ranks U hx hy) (I.patch.flag (w x)))
    (e hx.1 (U.in_sheet h hy)).symm).trans (I.mixedFactor_eq U hx hy).symm

#print axioms mixedFactor_sheet
#print axioms mixedFactor_resolved
#print axioms mixedFactor_metric
#print axioms hol_mixedFactor
end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
