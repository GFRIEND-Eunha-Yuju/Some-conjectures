import TestPositive50OpenNode
import TestNormal46Window
import SixModificationBridge

/-! # A single-valued period branch fixes the actual selected frame

The loop need not fit in a frame chart. Read its lift in the commuting
algebra using a germ of the given branch. Agreement of the resulting
readings uses the identity arrow on the window, not freeness of the
period group or a choice of a globally constant change of chart.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Filter Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Twelve.PeriodFrames Q478.Hodge
open Q478.Res Q478.Res.Glue Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.Resolved Positive.OrderComparison Positive.Active.LogPullback
open Positive.PathGeneration.LocalSystem
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc
  FinitePatch.irr FinitePatch.sm FinitePatch.qp FinitePatch.smT FinitePatch.inc

namespace Positive.Active.SelectedFrame
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  (F : SelectedFrame G H L f P)

private theorem gauge_read {u : P.T.ratPt} {i j : J.obj.ratPt}
    (hi : F.B.obj u ∈ F.A i) (hj : F.B.obj u ∈ F.A j)
    {g k : G} (h : ∀ᶠ y in 𝓝 (F.B.obj u), g • F.q i y = k • F.q j y)
    (z : F.C.Z.TotalSpace) (hz : F.C.Z.proj z = F.B.obj u)
    (v : Commutant (J := J) G H F.A F.q F.i₀) :
    conjugateLinear g (Charts.readFrame F.C.F F.C.Z i z v).val =
    conjugateLinear k (Charts.readFrame F.C.F F.C.Z j z v).val := by
  let r := J.identityPt (F.B.obj u)
  have hs : J.source r = F.B.obj u := J.es _
  have ht : J.target r = F.B.obj u := J.et _
  have e := F.B.identity_germ F.op F.C.charts.hs F.C.charts.ht F.respect u r hs ht
  have change : ∀ᶠ y in 𝓝 r, (k⁻¹ * g) • F.q i (J.source y) = F.q j (J.target y) := by
    rw [← hs] at h
    filter_upwards [F.C.charts.hs.continuousAt.eventually h,e] with y hy he
    rw [mul_smul,hy,inv_smul_smul,he]
  have eq := F.C.read_conjugate i j r (hs.symm ▸ hi) (ht.symm ▸ hj) z (hs.trans hz.symm) change v
  have unit : F.C.act r z = z := by unfold r; rw [← hz]; exact F.C.laws.unit z
  rw [unit] at eq
  rw [eq]
  apply LinearMap.ext
  intro x
  simp [conjugateLinear,conjugateMap,mul_smul]

/-- An arbitrary connected family of frames read in a common period gauge
has no holonomy between parameters with the same object. -/
theorem eq_of_branch {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (a : T → P.T.ratPt) (l : T → F.C.Z.TotalSpace) (hl : Continuous l)
    (lift : ∀ t, F.C.Z.proj (l t) = F.B.obj (a t)) (w : J.obj.ratPt → Flag I)
    (hw : ∀ t, ∃ g : G, ∀ᶠ y in 𝓝 (F.B.obj (a t)), g • F.q (F.B.obj (a t)) y = w y)
    (s t : T) (hst : a s = a t) : l s = l t := by
  let b := F.B.obj ∘ a
  have cb : Continuous b := (show F.C.Z.proj ∘ l = b from funext lift) ▸
    (F.C.covering.continuous.comp hl)
  choose g hg using hw
  let read (i : J.obj.ratPt) (k : G) (z : F.C.Z.TotalSpace) :=
    fun v ↦ conjugateLinear k (Charts.readFrame F.C.F F.C.Z i z v).val
  have same (i : J.obj.ratPt) (k : G) (x : T) (h : b x ∈ F.A i)
      (e : ∀ᶠ y in 𝓝 (b x), k • F.q i y = w y) :
      read i k (l x) = read (b x) (g x) (l x) := by
    funext v
    exact F.gauge_read (u := a x) h (F.mem _) ((e.and (hg x)).mono fun _ h ↦
      h.1.trans h.2.symm) _ (lift x) v
  have lc : IsLocallyConstant (fun x ↦ read (b x) (g x) (l x)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    let i := b x
    have hi : b x ∈ F.A i := F.mem _
    have hxl : l x ∈ (F.C.Z.localTriv i).source := by
      rw [Bundle.Trivialization.mem_source]
      change F.C.Z.proj (l x) ∈ F.C.Z.baseSet i
      rw [F.C.base,lift]; exact hi
    have cc : ContinuousAt (fun y ↦ (F.C.Z.localTriv i (l y)).2) x :=
      (((F.C.Z.localTriv i).continuousAt hxl).comp hl.continuousAt).snd
    have he : ∀ᶠ y in 𝓝 x, (F.C.Z.localTriv i (l y)).2 = (F.C.Z.localTriv i (l x)).2 :=
      cc.eventually ((isOpen_discrete _).eventually_mem (mem_singleton _))
    have hh : ∀ᶠ y in 𝓝 (b x), g x • F.q i y = w y := hg x
    filter_upwards [cb.continuousAt.eventually ((F.opened i).eventually_mem hi),
      cb.continuousAt.eventually (eventually_eventually_nhds.mpr hh),he] with y hy heq hyx
    refine (same i (g x) y hy heq).symm.trans ?_
    unfold read Charts.readFrame
    rw [hyx]
  have eb : b s = b t := congrArg F.B.obj hst
  have he := (lc.apply_eq_of_preconnectedSpace s t).trans
    (same (b s) (g s) t (eb ▸ F.mem (b s)) (by rw [← eb]; exact hg s)).symm
  obtain ⟨d,hd⟩ := F.C.deck.fibre (l s) (l t) ((lift s).trans (eb.trans (lift t).symm))
  have one : d⁻¹ = 1 := by
    apply LinearEquiv.ext
    intro v
    apply (Charts.readFrame F.C.F F.C.Z (b s) (l s)).injective
    rw [← F.C.read_deck,hd]
    apply Subtype.ext
    have h := congrFun he v
    apply LinearMap.ext
    intro x
    have k := LinearMap.congr_fun h (g s • x)
    simpa [read,conjugateLinear,conjugateMap] using k.symm
  rw [inv_eq_one.mp one,F.C.deck.one] at hd
  exact hd

/-- Fix *every* descended frame, without a single frame chart on the loop. -/
theorem fixed_of_branch {x : P.T.ratPt} (p : Path x x) (w : J.obj.ratPt → Flag I)
    (hw : ∀ t, ∃ g : G, ∀ᶠ y in 𝓝 (F.B.obj (p t)), g • F.q (F.B.obj (p t)) y = w y) :
    F.B.FixedLoop F.C.covering F.C.laws (.mk (p.map F.B.etale.continuous)) := by
  obtain ⟨ρ⟩ := F.has_restriction
  let := ρ.top
  apply (F.B.fixedLoop_iff F.C.covering F.C.laws ρ.hv ρ.comparison _).mpr
  intro v
  let u : F.B.base ⁻¹' {F.B.base x} := ⟨x,rfl⟩
  apply (ρ.comparison.over u).injective
  rw [← (F.B.represents_map p).apply ρ.comparison F.C.covering F.C.laws ρ.hv v]
  let b := ρ.comparison.over u v
  let r := p.map F.B.cont
  let l := F.C.covering.liftPath r.toContinuousMap b.val (r.source.trans b.property.symm)
  have lift (t) : F.C.Z.proj (l t) = r t := congrFun
    (F.C.covering.liftPath_lifts r.toContinuousMap b.val (r.source.trans b.property.symm)) t
  apply Subtype.ext
  exact (F.eq_of_branch p l l.continuous lift w hw 1 0 (p.target.trans p.source.symm)).trans
    (F.C.covering.liftPath_zero _ _ _)

#print axioms eq_of_branch
#print axioms fixed_of_branch
end Positive.Active.SelectedFrame
