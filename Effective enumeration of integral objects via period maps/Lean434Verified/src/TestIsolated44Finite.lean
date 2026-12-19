import TestIsolated44Core
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Frame44
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {X R Y : SchFT ℂ} {s t : R ⟶ X} {q : Y ⟶ X} {N : Nerve s t}

/-- Data obtained from a change-of-frame cocycle. Both the original and the
finite atlas of sections are remembered, with their actual transition functions. -/
structure Frames {I G : Type} [Group G] [TopologicalSpace G]
    (N : Nerve s t) (U : I → Set X.ratPt) (tr : I → I → X.ratPt → G)
    (c : I → I → R.ratPt → G) where
  B : FiberBundleCore I X.ratPt G
  base : B.baseSet = U
  coord : ∀ i j x v, B.coordChange i j x v = tr i j x * v
  cover : IsCoveringMap B.proj
  free : ∀ x, Function.Injective (fun g ↦ retDeck B g x)
  n : ℕ
  V : Fin n → Set X.ratPt
  u : ∀ i, V i → B.TotalSpace
  H : Subgroup G
  C : RetFrameCoord V u s.pt t.pt (retDeck B) (retBundleArrow B s.pt t.pt c) H
  good : Geo.SA.GoodCover univ V
  sections : ∀ i, Continuous (u i)
  proj : ∀ i x, B.proj (u i x) = x.val
  fg : Group.FG H
  ctr : ∀ i j, ContinuousOn (C.tr i j) (V i ∩ V j)
  car : ∀ i j, ContinuousOn (C.ar i j) (s.pt ⁻¹' V i ∩ t.pt ⁻¹' V j)
  unit : ∀ r ∈ N.units, ∀ i, s.pt r ∈ V i → C.ar i i r = 1
  comp : ∀ z i j k, s.pt (N.fst z) ∈ V i → t.pt (N.fst z) ∈ V j → t.pt (N.snd z) ∈ V k →
    C.ar j k (N.snd z) * C.ar i j (N.fst z) = C.ar i k (N.mul z)

section Build
variable {I G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {U : I → Set X.ratPt} (N : Nerve s t)

/-- Finite generation needs neither open projections on exceptional fibres nor a
continuous section of the resolved units. -/
theorem frames_of_matrices (ho : ∀ i, IsOpen (U i)) (hU : ∀ x, ∃ i, x ∈ U i)
    (tr : I → I → X.ratPt → G) (htr : ∀ i j, ContinuousOn (tr i j) (U i ∩ U j))
    (h1 : ∀ i x, x ∈ U i → tr i i x = 1)
    (hm : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → tr j k x * tr i j x = tr i k x)
    (c : I → I → R.ratPt → G)
    (hc : ∀ i j, ContinuousOn (c i j) (s.pt ⁻¹' U i ∩ t.pt ⁻¹' U j))
    (hchange : ∀ i j i' j' r, s.pt r ∈ U i → t.pt r ∈ U j → s.pt r ∈ U i' → t.pt r ∈ U j' →
      c i' j' r * tr i i' (s.pt r) = tr j j' (t.pt r) * c i j r)
    (hid : ∀ r ∈ N.units, ∀ i, s.pt r ∈ U i → c i i r = 1)
    (hcomp : ∀ z i j k, s.pt (N.fst z) ∈ U i → t.pt (N.fst z) ∈ U j → t.pt (N.snd z) ∈ U k →
      c j k (N.snd z) * c i j (N.fst z) = c i k (N.mul z)) :
    Nonempty (Frames N U tr c) := by
  choose e he es et using N.hasUnit
  obtain ⟨B,hB,hcoord,h,hf,ha,hover,hinj,htrans,hL,cont,hone,hmul,el,deck⟩ :=
    ret_bundle_transport U ho hU tr htr h1 hm s.pt t.pt c (s.continuous_pt s₀) (t.continuous_pt s₀)
      hc hchange e es et (fun i x hi ↦ hid _ (he x) i (by rwa [es]))
  obtain ⟨n,V,u,H,C,good,sec,pr,fg,ctr,car⟩ :=
    ret_frame_fg s t B.proj h hf (retDeck B) ha hover hinj htrans (retBundleArrow B s.pt t.pt c)
      hL cont hone hmul e es et el
  refine ⟨⟨B,hB,hcoord,h,hinj,n,V,u,H,C,good,sec,pr,fg,ctr,car,?_,?_⟩⟩
  · intro r hr i hi
    have hu := ret_bundle_arrow_id B s.pt t.pt c r (N.same r hr)
      (by rw [hB]; exact hid r hr) (u i ⟨s.pt r,hi⟩) (pr i ⟨s.pt r,hi⟩).symm
    exact (C.ar_id hinj i i _ r rfl (N.same r hr).symm hi hi hu).trans (C.tr_one hinj hone i _ hi)
  · intro z i j k hi hj hk
    exact C.ar_comp hinj hmul i j k _ _ _ (N.middle z).symm (N.left z) (N.right z) hi hj hk
      (fun g ↦ deck _ g _) (ret_bundle_arrow_comp B s.pt t.pt c _ _ _ (N.middle z)
        (N.left z) (N.right z) (by rw [hB]; exact hcomp z) _).symm
end Build

/-- Analytic inverses are constructed in the finite quotient itself; no lift of
inversion to a morphism of resolved arrows is necessary. -/
structure InverseData (s t : R ⟶ X) (q : Y ⟶ X) (act : R.ratPt → Y.ratPt → Y.ratPt) where
  back : R.ratPt → Y.ratPt → Y.ratPt
  continuous : Continuous (fun p : {p : R.ratPt × Y.ratPt // t.pt p.1 = q.pt p.2} ↦
    back p.val.1 p.val.2)
  target : ∀ r y, t.pt r = q.pt y → q.pt (back r y) = s.pt r
  left : ∀ r y, s.pt r = q.pt y → back r (act r y) = y
  right : ∀ r y, t.pt r = q.pt y → act r (back r y) = y

section Matrices
variable {J Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (Z : FiberBundleCore J X.ratPt Q) (tr : J → J → X.ratPt → Q)
    (coord : ∀ i j x v, Z.coordChange i j x v = tr i j x * v)
    (s t : R ⟶ X) (c : J → J → R.ratPt → Q)
    (hc : ∀ i j, ContinuousOn (c i j) (s.pt ⁻¹' Z.baseSet i ∩ t.pt ⁻¹' Z.baseSet j))
    (change : ∀ i j i' j' r, s.pt r ∈ Z.baseSet i → t.pt r ∈ Z.baseSet j →
      s.pt r ∈ Z.baseSet i' → t.pt r ∈ Z.baseSet j' →
      c i' j' r * tr i i' (s.pt r) = tr j j' (t.pt r) * c i j r)
    (d : Z.TotalSpace ≃ₜ Y.ratPt) (hd : ∀ z, q.pt (d z) = Z.proj z)

include coord hc change hd in
theorem on_model : Continuous (fun p : {p : R.ratPt × Y.ratPt // s.pt p.1 = q.pt p.2} ↦
    modelArrow Z s.pt t.pt c d p.val.1 p.val.2) := by
  apply d.continuous.comp
  apply ret_bundle_arrow_continuous_map Z tr coord s.pt t.pt c (s.continuous_pt s₀)
    (t.continuous_pt s₀) hc change (fun p : {p : R.ratPt × Y.ratPt // s.pt p.1 = q.pt p.2} ↦ p.val.1)
    (fun p ↦ d.symm p.val.2) continuous_subtype_val.fst (d.symm.continuous.comp continuous_subtype_val.snd)
  intro p
  rw [← hd,d.apply_symm_apply,p.property]

omit [DiscreteTopology Q] in
include hd in
theorem back_after (r : R.ratPt) (y : Y.ratPt) (hy : s.pt r = q.pt y) :
    modelArrow Z t.pt s.pt (fun j i w ↦ (c i j w)⁻¹) d r (modelArrow Z s.pt t.pt c d r y) = y := by
  have h : s.pt r = (d.symm y).1 := hy.trans (by change q.pt y = Z.proj _; rw [← hd,d.apply_symm_apply])
  unfold modelArrow
  rw [d.symm_apply_apply,← d.apply_symm_apply y] -- reduce in bundle coordinates
  rw [d.symm_apply_apply]
  apply congrArg d
  unfold retBundleArrow
  simp only [inv_mul_cancel_left]
  exact congrArg (fun x : X.ratPt ↦ (⟨x,(show Q from (d.symm y).2)⟩ : Z.TotalSpace)) h

include coord hc change hd in
def model_inverse : InverseData s t q (modelArrow Z s.pt t.pt c d) where
  back := modelArrow Z t.pt s.pt (fun j i w ↦ (c i j w)⁻¹) d
  continuous := by
    apply on_model Z tr coord t s _ _ _ d hd
    · intro j i
      rw [inter_comm]
      exact (show Continuous (fun x : Q ↦ x⁻¹) from continuous_of_discreteTopology).comp_continuousOn
        (hc i j)
    · intro j i j' i' r hj hi hj' hi'
      apply (inv_mul_eq_iff_eq_mul).mpr
      rw [← mul_assoc,change i j i' j' r hi hj hi' hj',mul_inv_cancel_right]
  target _ _ _ := hd _
  left := back_after Z s t c d hd
  right r y hy := by
    simpa only [inv_inv] using back_after Z t s (fun j i w ↦ (c i j w)⁻¹) d hd r y hy
end Matrices

section Realize
variable {I G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {U : I → Set X.ratPt} {tr : I → I → X.ratPt → G} {c : I → I → R.ratPt → G}
    (F : Frames N U tr c) (φ : FiniteImage F.H) [TopologicalSpace φ.carrier]

structure TwoSided extends Realization N F.C φ where
  inv : InverseData s t q (modelArrow Z s.pt t.pt (fun i j r ↦ φ.map (F.C.ar i j r)) d)

/-- Algebraize the quotient on the entire smooth base, without restricting to
any rank or isomorphism locus. -/
theorem Frames.realize [DiscreteTopology φ.carrier] [Smooth X.π] : Nonempty (TwoSided F φ) := by
  have := φ.finite
  obtain ⟨ht,ha⟩ := ret_frame_map_continuous φ.map F.ctr F.car
  let tr' := fun i j x ↦ φ.map (F.C.tr i j x)
  let c' := fun i j r ↦ φ.map (F.C.ar i j r)
  have h1 (i x) (hi : x ∈ F.V i) : tr' i i x = 1 := by
    exact (congrArg φ.map (F.C.tr_one F.free (ret_deck_laws F.B).1 i x hi)).trans (map_one _)
  have hm (i j k x) (hi : x ∈ F.V i) (hj : x ∈ F.V j) (hk : x ∈ F.V k) :
      tr' j k x * tr' i j x = tr' i k x := by
    unfold tr'
    rw [← map_mul,F.C.tr_mul F.free (ret_deck_laws F.B).2.1 i j k x hi hj hk]
  let Z := retBundleCore F.V F.good.isOpen F.good.cover tr' ht h1 hm
  have coord : ∀ i j x v, Z.coordChange i j x v = tr' i j x * v := fun _ _ _ _ ↦ rfl
  have change : ∀ i j i' j' r, s.pt r ∈ Z.baseSet i → t.pt r ∈ Z.baseSet j →
      s.pt r ∈ Z.baseSet i' → t.pt r ∈ Z.baseSet j' →
      c' i' j' r * tr' i i' (s.pt r) = tr' j j' (t.pt r) * c' i j r := by
    intro i j i' j' r hi hj hi' hj'
    unfold c' tr'
    rw [← map_mul,← map_mul,F.C.ar_change F.free (ret_deck_laws F.B).2.1
      (fun y g a h ↦ ret_bundle_arrow_deck F.B s.pt t.pt c y g (F.u a ⟨s.pt y,h⟩))
        i j i' j' r hi hj hi' hj']
  obtain ⟨hZ,sZ,_⟩ := ret_bundle_cover Z
  obtain ⟨Y,q,d,hf,he,hd⟩ := LocalSystem.smooth_finite_covering (O := X) Z.proj hZ
  have surj : Surjective q.hom := by
    apply resolve_surjective q (s := s₀)
    intro x
    obtain ⟨z,hz⟩ := sZ x
    exact ⟨d z,(hd z).trans hz⟩
  let back := model_inverse Z tr' coord s t c' ha change d hd
  have hq (y : Y.ratPt) : Z.proj (d.symm y) = q.pt y := by rw [← hd,d.apply_symm_apply]
  refine ⟨⟨⟨Z,rfl,coord,Y,q,hf,he,surj,d,hd,?_⟩,back⟩⟩
  refine ⟨on_model Z tr' coord s t c' ha change d hd,fun _ _ _ ↦ hd _,?_,?_,?_⟩
  · intro r hr y hy
    unfold modelArrow
    refine (congrArg d (ret_bundle_arrow_id Z s.pt t.pt _ r (N.same r hr) ?_ (d.symm y)
      (hy.trans (hq y).symm))).trans (d.apply_symm_apply y)
    intro i hi
    rw [F.unit r hr i hi,map_one]
  · intro z y _
    unfold modelArrow
    rw [d.symm_apply_apply]
    apply congrArg d
    apply ret_bundle_arrow_comp Z s.pt t.pt _ _ _ _ (N.middle z) (N.left z) (N.right z)
    intro i j k hi hj hk
    rw [← map_mul,F.comp z i j k hi hj hk]
  · intro r
    refine ⟨fun y _ ↦ hd _,?_,?_⟩
    · intro x hx y hy eq
      exact (back.left r x (Eq.symm hx)).symm.trans ((congrArg (back.back r) eq).trans
        (back.left r y (Eq.symm hy)))
    · intro y hy
      exact ⟨back.back r y,back.target r y (Eq.symm hy),back.right r y (Eq.symm hy)⟩
end Realize
end Positive.TheoremSix.Isolated.Frame44
