import GenusMarkOff40
import GenusActiveMark40

/-! # From rounded scalar coefficients to trials on the actual pulled-back line -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback PolyDisc
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj SheetModel.inc IsProjective.isProper

namespace Deng.HolCocycle
universe u
variable {X : Type} [TopologicalSpace X] [Plots X] {I : Type u}
    {Y : SchFT ℂ} {E : Set Y.X} (C : HolCocycle X I)
    (a : Off E → X) (ha : ∀ p, HolAt a p)

/-- Glue a single germ of coefficients, on the full open, using a radius
from a possibly different boundary. There is no global marking hypothesis. -/
theorem trial_of_coefficients {n : ℕ} {T : HolLine (Off E)}
    (j : FramePull a (C.line ^ n) T 1) (m : I → X → ℝ) (w : X → ℝ)
    (hm : ∀ i x, x ∈ C.domain i → m i x = ‖vals (C.frame i).val x‖ ^ 2 * w x)
    {D₀ : Set Y.X} {y : Y.ratPt} (e : Equation D₀ y)
    (c : I → Off E → ℂ) (l : Off E → ℝ)
    (hc : ∀ᶠ p in punct E y,
      (∀ i, p ∈ (C.pullAlong a ha).domain i → HolAt (c i) p ∧ c i p ≠ 0 ∧
        l p = ‖c i p‖ * Real.sqrt (m i (a p)) ^ n) ∧
      (∀ i j, p ∈ (C.pullAlong a ha).domain i → p ∈ (C.pullAlong a ha).domain j →
        c i p * (C.pullAlong a ha).factor i j p ^ n = c j p))
    (hb : AtRadius e l) :
    ∃ t : (HolSheaf (Off E)).Rawˣ, (∀ᶠ p in punct E y, T.RegAt p t) ∧
      AtRadius e (MetricCocycle.length (((fun x ↦ Real.sqrt (w x)) ^ n) ∘ a) t) := by
  let D := C.pullAlong a ha
  have hval (i : I) (p : Off E) (hp : p ∈ D.domain i) :
      vals (D.frame i).val p = vals (C.frame i).val (a p) := by
    rw [D.value_frame hp,C.value_frame (show a p ∈ C.domain i from hp)]
    rfl
  choose u hu using fun i ↦ j (C.frame i ^ n)
  have eq (i : I) (p : Off E) (hp : p ∈ D.domain i) :
      vals (D.frame i ^ n).val p = vals (u i).val p := by
    rw [(hu i p).2,Pi.one_apply,one_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
      map_pow,map_pow,Pi.pow_apply,Pi.pow_apply,hval i p hp]
  obtain ⟨s,hs,he⟩ := match_frames (D.line ^ n) T D.domain D.opened D.cover
    (fun i ↦ D.frame i ^ n) u
    (fun i p hp ↦ (D.regular hp).pow n)
    (fun i p hp ↦ (hu i p).1 ((C.regular hp).pow n))
    (fun i k p hi hk ↦ by rw [eq i p hi,eq k p hk])
  have one (p : Off E) : vals s.val p = 1 := by
    obtain ⟨i,hi⟩ := D.cover p
    exact mul_right_cancel₀ (vals_ne (D.frame i ^ n) p)
      ((he i p hi).trans (by rw [one_mul,eq i p hi]))
  rw [punct,away,eventually_comap,eventually_nhdsWithin_iff] at hc
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp hc
  have hp (p : Off E) (hv : p.val ∈ U) := hU hv p.property p rfl
  obtain ⟨t,hr,ht⟩ := D.power_frame n (ho.preimage continuous_subtype_val) c
    (fun i p hv hi ↦ ⟨((hp p hv).1 i hi).1,((hp p hv).1 i hi).2.1⟩)
    (fun i k p hv hi hk ↦ (hp p hv).2 i k hi hk)
  have hl : MetricCocycle.length (((fun x ↦ Real.sqrt (w x)) ^ n) ∘ a) (s*t) =ᶠ[punct E y] l := by
    filter_upwards [punct_mem E (ho.mem_nhds hy)] with p hv
    have hi := D.mem_anchor p
    rw [MetricCocycle.length,Units.val_mul,map_mul,Pi.mul_apply,one,one_mul,
      ht _ p hv hi,hval _ _ hi,((hp p hv).1 _ hi).2.2,hm _ _ hi,norm_mul,norm_pow,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),mul_pow,mul_assoc]
    rfl
  refine ⟨s*t,?_,?_⟩
  · filter_upwards [punct_mem E (ho.mem_nhds hy)] with p hv
    rw [← hs,Units.val_mul]
    exact LineBundle.regAt_principal_mul.mpr (hr p hv)
  · obtain ⟨hs',α,B,hα,hB,hb'⟩ := hb
    refine ⟨?_,α,B,hα,hB,?_⟩
    · intro ε hε
      obtain ⟨K,hK,hk⟩ := hs' ε hε
      exact ⟨K,hK,by filter_upwards [hl,hk] with p heq hk' using heq.symm ▸ hk'⟩
    · filter_upwards [hl,hb'] with p heq hk'
      rw [heq]; exact hk'

#print axioms trial_of_coefficients
end Deng.HolCocycle
end Positive.Active
end
