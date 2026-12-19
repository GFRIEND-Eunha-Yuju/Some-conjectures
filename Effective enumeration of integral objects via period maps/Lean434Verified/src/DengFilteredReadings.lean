import DengLineMonic
import DengLengthContinuous
import DengMetricCocycle

/-! # The zero-weight stalk of a graded piece in several flat charts

We use one (possibly discontinuous) pointwise choice of coordinates to store
values. Holomorphicity is tested after moving to each flat chart, by a local
lift to the filtration step. Neither the pointwise choice nor the orthogonal
projection of that lift has to be holomorphic. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}

/-- A bound along the divisor suffices; continuity in a regular chart
supplies the estimates at the remaining centres. -/
theorem MetricCocycle.Upper.slow_all {L : HolLine (Off D)} {w : Off D → ℝ}
    {u : (HolSheaf (Off D)).Rawˣ} (hu : MetricCocycle.Upper D U (MetricCocycle.length w u))
    (hd : IsClosed D) (hc : MetricCocycle.RegularWeight L w)
    (hr : ∀ p : Off D, p.val ∈ U → L.RegAt p u) (hy : y ∈ U) (a : Equation D y) :
    Slow (punct D y) (fun q ↦ a.radius q.val) (MetricCocycle.length w u) := by
  by_cases h : y.val.support ∈ D
  · exact hu y hy h a
  let p : Off D := ⟨y,h⟩
  have ht : Tendsto (fun q : Off D ↦ q) (punct D y) (𝓝 p) :=
    tendsto_subtype_rng.mpr (punct_nhds D y)
  intro ε hε
  let v := MetricCocycle.length w u
  have hv : Tendsto v (punct D y) (𝓝 (v p)) := (hc u p (hr p hy)).tendsto.comp ht
  have ha : Tendsto (fun q : Off D ↦ (a.radius q.val) ^ ε) (punct D y) (𝓝 (a.radius y ^ ε)) :=
    (a.holAt_evalFn.continuousAt.norm.rpow_const (Or.inr hε.le)).tendsto.comp (punct_nhds D y)
  let c := v p * a.radius y ^ ε
  refine ⟨|c| + 1, by positivity, ?_⟩
  filter_upwards [(hv.mul ha).eventually_lt_const ((le_abs_self c).trans_lt (lt_add_one _)),
    (punct_val D y).eventually (a.pos hd)] with q hq hpos
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
  exact hq.le

variable {E H ι : Type} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Linear tests for a graded bundle on the open part; in the application
`read` is actual flat transport from an anchor to the indicated chart. -/
structure FilteredReadings (D : Set Y.X) (U : Set Y.ratPt) (ι E H : Type)
    [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H] where
  domain : ι → OffOn D U → Prop
  read : ∀ i p, domain i p → E →ₗ[ℂ] E
  step : ι → OffOn D U → Submodule ℂ E
  proj : ι → OffOn D U → E →ₗ[ℂ] E
  metric : OffOn D U → E →ₗ[ℂ] H

namespace FilteredReadings
variable (C : FilteredReadings D U ι E H) (s t : OffOn D U → E)

def LiftAt (p : OffOn D U) : Prop :=
  ∀ i, C.domain i p → ∃ v : OffOn D U → E,
    (∀ l : E →ₗ[ℂ] ℂ, HolAt (fun q ↦ l (v q)) p) ∧
    ∀ᶠ q in 𝓝 p, ∀ h : C.domain i q,
      v q ∈ C.step i q ∧ C.proj i q (v q) = C.read i q h (s q)

def Weight (y : Y.ratPt) : Prop :=
  (∀ᶠ p in punctOn D y U, C.LiftAt s p) ∧
  ∀ᶠ z in 𝓝 y, ∀ a : Equation D z, Slow (punctOn D z U)
    (fun p ↦ a.radius p.val.val) (fun p ↦ ‖C.metric p (s p)‖)

variable {s t C}
theorem Weight.add (hs : C.Weight s y) (ht : C.Weight t y) : C.Weight (s+t) y := by
  constructor
  · filter_upwards [hs.1, ht.1] with p hp hq i hi
    obtain ⟨v,hv,hv'⟩ := hp i hi
    obtain ⟨u,hu,hu'⟩ := hq i hi
    refine ⟨v+u, fun l ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, map_add]; exact (hv l).add (hu l)
    filter_upwards [hv', hu'] with q h₁ h₂ h
    simp only [Pi.add_apply, map_add, (h₁ h).2, (h₂ h).2]
    exact ⟨Submodule.add_mem _ (h₁ h).1 (h₂ h).1, trivial⟩
  filter_upwards [hs.2, ht.2] with z hz hz' a
  apply ((hz a).add (hz' a)).mono
  filter_upwards with p
  rw [Pi.add_apply, map_add]; exact norm_add_le _ _

theorem Weight.smul (hs : C.Weight s y) (a : HolOs y) :
    C.Weight ((fun p : OffOn D U ↦ a.rep p.val.val) • s) y := by
  constructor
  · have ht := (punct_nhds D y).comp (punctOn_val D y U)
    filter_upwards [hs.1, ht.eventually a.holAt_rep.eventually] with p hp ha i hi
    obtain ⟨v,hv,hv'⟩ := hp i hi
    refine ⟨fun q ↦ a.rep q.val.val • v q, fun l ↦ ?_, ?_⟩
    · simp only [map_smul, smul_eq_mul]
      exact (ha.comp (hol_val_val p)).mul (hv l)
    filter_upwards [hv'] with q hq h
    simp only [Pi.smul_apply', map_smul, (hq h).2]
    exact ⟨Submodule.smul_mem _ _ (hq h).1, trivial⟩
  filter_upwards [hs.2, a.holAt_rep.eventually] with z hz ha b
  have ht := (punct_nhds D z).comp (punctOn_val D z U)
  simp only [Pi.smul_apply', map_smul, norm_smul]
  exact (hz b).bounded_mul (B := ‖a.rep z‖ + 1) (by positivity)
    (((ha.continuousAt.tendsto.comp ht).norm.eventually_lt_const (lt_add_one _)).mono
      fun _ h ↦ h.le) (Eventually.of_forall fun _ ↦ norm_nonneg _)

scoped instance localScalars : Module (HolOs y) (Germ (punctOn D y U) E) :=
  Module.compHom _ (punctureHom D y U)

variable (C) in
def stalk (y : Y.ratPt) : Submodule (HolOs y) (Germ (punctOn D y U) E) where
  carrier := {g | ∃ s, C.Weight s y ∧ (↑s : Germ (punctOn D y U) E) = g}
  zero_mem' := by
    refine ⟨0, ⟨?_, ?_⟩, Germ.coe_zero⟩
    · filter_upwards with p i hi
      refine ⟨0, fun l ↦ by simp only [Pi.zero_apply, map_zero]; exact regAt_const, ?_⟩
      filter_upwards with q h
      simp
    filter_upwards with z a ε _
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards with p
    simp only [Pi.zero_apply, map_zero, norm_zero, one_mul]
    exact Real.rpow_nonneg (norm_nonneg _) _
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨s+t,hs.add ht,Germ.coe_add _ _⟩
  smul_mem' := by
    rintro a _ ⟨s,hs,rfl⟩
    exact ⟨_,hs.smul a,Germ.coe_smul' _ _⟩

def line (hs : C.Weight s y) : HolOs y →ₗ[HolOs y] C.stalk y :=
  LinearMap.toSpanSingleton (HolOs y) (C.stalk y) ⟨↑s,s,hs,rfl⟩

theorem line_injective (hs : C.Weight s y) (hd : SNC Y.π D) (ho : IsOpen U) (hy : y ∈ U)
    (hn : ∀ᶠ p in punctOn D y U, s p ≠ 0) : Function.Injective (line hs) := by
  intro a b h
  apply punctureHom_injective hd ho hy
  apply Germ.coe_eq.mpr
  have he : ∀ᶠ p in punctOn D y U, a.rep p.val.val • s p = b.rep p.val.val • s p :=
    Germ.coe_eq.mp (show (↑((fun p : OffOn D U ↦ a.rep p.val.val) • s) :
      Germ (punctOn D y U) E) = ↑((fun p : OffOn D U ↦ b.rep p.val.val) • s) from
      congrArg Subtype.val h)
  filter_upwards [hn,he] with p hp heq using smul_left_injective ℂ hp heq

end FilteredReadings
end Positive.Active.Deng
end
