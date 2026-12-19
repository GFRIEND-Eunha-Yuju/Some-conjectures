import DengGradeBounds
import DengWeightColumns

/-! # Zero weight of graded columns and generation of every graded stalk

This is the quotient-metric calculation on a whole open set. Inputs on the
columns refer to holomorphic representatives and to a uniform estimate for
coordinates modulo the next step, not to a parabolic metric or a dual frame.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent

namespace BoxMarking
variable {r h a} {n d : ℕ} {A : Finset (Fin n)} {A' : Finset (Fin d)}
    {ρ s ρ' s' : ℝ} {φ : Cn n → P.O.ratPt} {ψ : Cn d → P.O.ratPt}
    {m : r.BoxMarking h a φ A ρ s} {δ : ℝ} {p : ℤ} {l l' : ℕ}
namespace QuotColumns
variable (X : m.QuotColumns δ p l) (Y : m.QuotColumns δ (p-1) l')
    (hδ : 0 < δ) (hδρ : δ ≤ ρ)
variable {Z : SchFT ℂ} {D : Set Z.X} {U : Set Z.ratPt}
set_option maxHeartbeats 3300000

/-- Transfer both estimates at once, using the quotient representative for
one direction and contraction for the other. The exponent is strictly below
one and the slow factor is independent of the test vector. -/
theorem quotient_estimates {s₀ : ℝ} (hs : 0 < s₀) (hsδ : s₀ < δ)
    {C : ℝ} (hC : 0 < C) :
    ∃ (b₀ : ℝ) (K : Cn n → ℝ), b₀ < 1 ∧ (∀ t, 0 ≤ K t) ∧
      (∀ t ∈ sncSubbox A s₀,
        (∀ j, ‖X.v j t‖ ≤ C) →
        (∀ (u : Cn l) (v : Cn k), (∑ j, u j • X.v j t) - v ∈ m.gauged (p+1) t → ‖u‖ ≤ C * ‖v‖) →
        (∀ j, ‖X.gradeMeter hδ hδρ t (Pi.single j 1)‖ ≤ K t) ∧
        ∀ u, (∏ i ∈ A, ‖t i‖) ^ b₀ * ‖u‖ ≤ K t * ‖X.gradeMeter hδ hδρ t u‖) ∧
      ∀ {W : Type*} {f : Filter W} {q : W → Cn n}, (∀ᶠ w in f, q w ∈ sncSubbox A s₀) →
        Slow f (fun w ↦ ∏ i ∈ A, ‖q w i‖) (K ∘ q) := by
  obtain ⟨b₀,K,hb,hK,hd,hs'⟩ := subpolar_bound m.commute m.character_unit m.horiz hs (hsδ.trans_le hδρ)
  refine ⟨b₀,fun t => C * K t,hb,fun t => mul_nonneg hC.le (hK t),?_,?_⟩
  · intro t ht hu hl
    have ht' : t ∈ sncBox A δ := fun i => ⟨(ht i).1.trans_lt hsδ,(ht i).2⟩
    constructor
    · intro j
      refine (X.grade_single_le hδ hδρ ht' j).trans (((hd _ ht (X.v j t)).1).trans ?_)
      exact (mul_le_mul_of_nonneg_left (hu j) (hK _)).trans_eq (mul_comm _ _)
    · intro u
      obtain ⟨v,hv,he⟩ := X.grade_representative hδ hδρ ht' u
      have hR := Real.rpow_nonneg (Finset.prod_nonneg fun i (_ : i ∈ A) => norm_nonneg (t i)) b₀
      refine (mul_le_mul_of_nonneg_left (hl u v hv) hR).trans ?_
      rw [mul_left_comm _ C,mul_assoc C,← he]
      exact mul_le_mul_of_nonneg_left (hd _ ht v).2 hC.le
  · intro W f q hq
    exact (hs' hq).bounded_mul (b := fun _ => C) hC (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => hK _)

/-- Every flat coordinate column of the grade lies in the zero-weight sheaf,
and these coordinates generate *all* of its weight-zero germs. -/
theorem grade_weight_basis (hD : SNC Z.π D) (hU : IsOpen U)
    (c : Z.ratPt → Cn n) (hc : HolOn c U) (hi : ∀ y ∈ U, c y ∈ interiorBox n δ)
    (ho : ∀ q : OffOn D U, c q.val.val ∈ sncBox A δ)
    (he : ∀ y ∈ U, ∃ a : Equation D y, ∀ z ∈ U, a.radius z = ∏ i ∈ A, ‖c z i‖)
    {C : ℝ} (hC : 0 < C) (hu : ∀ q : OffOn D U, ∀ j, ‖X.v j (c q.val.val)‖ ≤ C)
    (hl : ∀ q : OffOn D U, ∀ u : Cn l, ∀ v : Cn k,
      (∑ j, u j • X.v j (c q.val.val)) - v ∈ m.gauged (p+1) (c q.val.val) → ‖u‖ ≤ C * ‖v‖) :
    let M' := X.metricOn hδ hδρ D U c
    ∃ hw : ∀ i, ZeroWeight M' (flatColumn i),
      ∀ y, ∀ hy : y ∈ U, Function.Bijective (weightMap (fun i ↦ (hw i).near (hU.mem_nhds hy))) := by
  intro M'
  let w := fun q : OffOn D U ↦ c q.val.val
  have bounds (y) (hy : y ∈ U) : ∃ (a : Equation D y) (b₀ : ℝ) (K : OffOn D U → ℝ),
      b₀ < 1 ∧ Slow (punctOn D y U) (fun q ↦ a.radius q.val.val) K ∧
      ∀ᶠ q in punctOn D y U, (∀ i, ‖M' q (flatColumn i q)‖ ≤ K q) ∧ ∀ u,
        a.radius q.val.val ^ b₀ * ‖u‖ ≤ K q * ‖M' q u‖ := by
    obtain ⟨ε,hε,hεδ⟩ := exists_between ((pi_norm_lt_iff hδ).mpr (hi y hy))
    have hp := (norm_nonneg _).trans_lt hε
    have hy' : c y ∈ interiorBox n ε := (pi_norm_lt_iff hp).mp hε
    have hn : ∀ᶠ q in punctOn D y U, w q ∈ sncSubbox A ε := by
      have hq := (hc hy).continuousAt.tendsto.comp ((punct_nhds D y).comp (punctOn_val D y U))
      filter_upwards [hq.eventually (open_interiorBox.eventually_mem hy')] with q h i
      exact ⟨(h i).le,(ho q i).2⟩
    obtain ⟨b₀,K,hb,_,hd,hslow⟩ := X.quotient_estimates hδ hδρ hp hεδ hC
    obtain ⟨a,ha⟩ := he y hy
    have eq (q : OffOn D U) : a.radius q.val.val = ∏ i ∈ A, ‖w q i‖ := ha _ q.property
    refine ⟨a,b₀,K ∘ w,hb,?_,?_⟩
    · simp only [eq]; exact hslow hn
    · filter_upwards [hn] with q hq
      rw [eq]
      exact hd _ hq (hu q) (hl q)
  have hw (i : Fin l) : ZeroWeight M' (flatColumn i) := by
    refine ⟨fun _ _ ↦ regAt_const,fun y hy e ↦ ?_⟩
    obtain ⟨a,_,_,_,hs,hb⟩ := bounds y hy
    rw [Slow.offOn_equation_iff hD.isClosed e a]
    exact hs.mono (hb.mono fun _ hp => hp.1 i)
  refine ⟨hw,fun y hy ↦ ⟨weightMap_injective hD hU hy _ ?_,?_⟩⟩
  · filter_upwards with q
    have eh : (fun i : Fin l => flatColumn i q) = ⇑(Pi.basisFun ℂ (Fin l)) := by
      funext i; rw [Pi.basisFun_apply]; rfl
    rw [eh]; exact (Pi.basisFun ℂ (Fin l)).linearIndependent
  · obtain ⟨a,b₀,K,hb,hs,hd⟩ := bounds y hy
    have hr := (punctOn_val D y U).eventually ((punct_val D y).eventually (a.pos hD.isClosed))
    obtain ⟨α,B,hα,hB,hL⟩ := hs.uniform_subpolar (V := fun u : Cn l => ‖u‖)
      (F := fun q u => ‖M' q u‖) hb hr (fun _ _ => norm_nonneg _) (hd.mono fun _ h => h.2)
    refine weightMap_surjective_of_metric_lower hD hU hy a hw hα hB ?_
    filter_upwards [hL] with q hq u
    have eq : (∑ i, u i • flatColumn i q) = u := by
      ext j; simp [flatColumn,Finset.sum_apply,Pi.single_apply]
    have em := congrArg (M' q) eq
    simp only [map_sum,map_smul] at em
    rw [em]
    exact hq u

#print axioms quotient_estimates
#print axioms grade_weight_basis
end QuotColumns
end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
