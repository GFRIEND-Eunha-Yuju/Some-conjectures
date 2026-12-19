import DengWeightHiggs
import DengLogFrame

/-! # One-sided metric comparisons on the common complement

To carry a line into a zero-weight extension one does not need a unitary
identification of the two bundles. An injective matrix with a logarithmic
upper estimate on one punctured neighbourhood suffices. Its rank and target
rank may differ. No estimate for a left inverse is used here. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {ι κ : Type*} {V W : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p}
  {A : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}

theorem puncturedAction_injective (h : ∀ᶠ p in punctOn D y U, Function.Injective (A p)) :
    Function.Injective (puncturedAction y A) := by
  intro g g'
  refine Germ.inductionOn₂ g g' ?_
  intro s t he
  rw [puncturedAction_apply, puncturedAction_apply, Germ.coe_eq] at he
  exact Germ.coe_eq.mpr ((h.and he).mono fun _ hp => hp.1 hp.2)

variable [DecidableEq ι]

theorem weightHiggs_injective [Fintype ι] (hD : IsClosed D) (ha : HiggsNear m n y A)
    (hi : ∀ᶠ p in punctOn D y U, Function.Injective (A p)) :
    Function.Injective (weightHiggs hD ha) := by
  intro g g' he
  apply Subtype.ext
  exact puncturedAction_injective hi (congrArg Subtype.val he)

/-- The comparison is tested only at the original centre, with no uniformity
in the equation or the exponent required. The logarithmic powers may be real. -/
theorem HiggsNear.of_log_comparison {I : Type*} [Fintype I] {φ : Y.ratPt → I → ℂ}
    (hD : IsClosed D) (a : Equation D y) (hφ : HolAt φ y)
    (he : ∀ p, a.evalFn p = ∏ i, φ p i)
    (ha : ∀ᶠ p in punctOn D y U, ∀ i j, HolAt (fun q => A q (Pi.single i 1) j) p)
    {α : I → ℝ} (k : I → ℝ) (hα : ∀ i, 0 ≤ α i) {B : ℝ} (hB : 0 < B)
    (hb : ∀ᶠ p in punctOn D y U, ∀ v,
      ‖n p (A p v)‖ ≤ (B * logFrameSize α k (φ p.val.val)) * ‖m p v‖) :
    HiggsNear m n y A := by
  refine ⟨ha, ?_⟩
  have hs : ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U, ∀ v,
      ‖n p (A p v)‖ ≤ (B * logFrameSize α k (φ p.val.val)) * ‖m p v‖ := by
    simp only [punctOn, punct, comap_comap, away, eventually_comap] at hb ⊢
    exact eventually_nhds_nhdsWithin.mpr hb
  filter_upwards [hs, a.logLocus_mem hφ] with z hz hz' b ε hε
  obtain ⟨C, hC, hc⟩ := a.slow_of_log_frame_bound (U := U) hD he hz' b k hα
    (f := fun p => B * logFrameSize α k (φ p.val.val)) hB
    (Eventually.of_forall fun _ => le_rfl) ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hz, hc] with p hp hp' v
  exact (hp v).trans (mul_le_mul_of_nonneg_right hp' (norm_nonneg _))

#print axioms puncturedAction_injective
#print axioms weightHiggs_injective
#print axioms HiggsNear.of_log_comparison
end Positive.Active.Deng
end
