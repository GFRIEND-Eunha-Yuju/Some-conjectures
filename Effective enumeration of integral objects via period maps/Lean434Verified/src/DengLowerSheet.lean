import DengSheetSection
import DengTopIdentify

/-! # Opposite one-sided bounds on a deep sheet

The source is tested only from above and the target only from below. In
particular a target with a pole need not satisfy an adapted upper bound.
The boundary that is enlarged need only be closed, not SNC. The full
boundary remains SNC for removal of a subpolar singularity. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
namespace Positive.Active.Deng.TopIdentify
open MetricCocycle
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

/-- At a new component use exponent zero; at an old component keep a
strictly subunit exponent, taking its nonnegative part first. -/
theorem Lower.extra {Y : SchFT ℂ} {D E : Set Y.X} {V : Set Y.ratPt} {l : Off D → ℝ}
    (i : D ⊆ E) (hE : SNC Y.π E) (hD : IsClosed D) (hl : ∀ p, 0 < l p)
    (hc : ∀ p : Off D, p.val ∈ V → ContinuousAt l p) (ha : Lower D V l) :
    Lower E V (l ∘ forgetOff i) := by
  intro y hy he
  obtain ⟨b⟩ := equation_exists hE.isCartier y
  refine ⟨b,?_⟩
  have small {F : Set Y.X} (hF : IsClosed F) (hf : y.val.support ∈ F) (a : Equation F y) :
      ∀ᶠ p in punct F y, a.radius p.val < 1 := by
    have ht := a.holAt_evalFn.continuousAt.tendsto.norm.comp (punct_nhds F y)
    rw [a.evalFn_zero hF hf, norm_zero] at ht
    exact ht.eventually_lt_const zero_lt_one
  have hpos : ∀ᶠ p in punct E y, 0 < b.radius p.val :=
    (punct_val E y).eventually (b.pos hE.isClosed)
  by_cases hd : y.val.support ∈ D
  · have ht : Tendsto (forgetOff i) (punct E y) (punct D y) := by
      apply tendsto_comap_iff.mpr
      exact (punct_val E y).mono_right (nhdsWithin_mono _ (fun _ hp h => hp (i h)))
    obtain ⟨a, α, B, hα, hB, hb⟩ := ha y hy hd
    obtain ⟨K, hK, hk⟩ := a.extra_bound b i
    have hbound := (punct_nhds E y).eventually hk
    let β := max 0 α
    have hβ : 0 ≤ β := le_max_left _ _
    have hnorm : ∀ᶠ p in punct D y, (l p)⁻¹ ≤ B * a.radius p.val ^ (-β) := by
      filter_upwards [hb, (punct_val D y).eventually (a.pos hD),
        small hD hd a] with p hp h0 h1
      exact hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
        h0 h1.le (neg_le_neg (le_max_right 0 α))) hB.le)
    have hi := inv_pos.mpr hK
    refine ⟨β, B * (K⁻¹) ^ (-β), max_lt zero_lt_one hα,
      mul_pos hB (Real.rpow_pos_of_pos hi _), ?_⟩
    filter_upwards [ht.eventually hnorm, hbound, hpos] with p hp hk' h0
    rw [mul_assoc, ← Real.mul_rpow hi.le h0.le]
    exact hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hi h0)
      ((inv_mul_le_iff₀ hK).mpr hk') (neg_nonpos.mpr hβ)) hB.le)
  · let q : Off D := ⟨y, hd⟩
    have ht : Tendsto (forgetOff i) (punct E y) (𝓝 q) :=
      tendsto_subtype_rng.mpr (punct_nhds E y)
    have tl := (hc q hy).tendsto.comp ht
    refine ⟨0, (l q)⁻¹ + 1, zero_lt_one, add_pos (inv_pos.mpr (hl q)) zero_lt_one, ?_⟩
    filter_upwards [(tl.inv₀ (hl q).ne').eventually_lt_const (lt_add_one _)] with p hp
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact hp.le

end Positive.Active.Deng.TopIdentify

namespace Positive.Active.Deng.MetricCocycle
open TopIdentify
variable {Y Z : SchFT ℂ} {D : Set Y.X} {B E : Set Z.X} {A : Y.X.Line} {M : Z.X.Line}
    {L : HolLine (Off D)} {K : HolLine (Off B)} {w : Off D → ℝ} {v : Off B → ℝ}
    {f : Off D → ℂ} {k : Off B → ℂ}

theorem Presents.enlarge_lower (i : B ⊆ E) (hE : SNC Z.π E) (hB : IsClosed B)
    (hv : ∀ p, 0 < v p) (hc : ∀ (u : (HolSheaf (Off B)).Rawˣ) p,
      K.RegAt p u → ContinuousAt (length v u) p)
    (h : Presents B K M k (fun V u => Lower B V (length v u)))
    {T : HolLine (Off E)} {g : Off E → ℂ} {s : Off E → ℝ}
    (j : FramePull (forgetOff i) K T g) (e : ∀ p, v (forgetOff i p) = ‖g p‖ * s p) :
    Presents E T M (g * (k ∘ forgetOff i)) (fun V u => Lower E V (length s u)) := by
  intro z
  obtain ⟨U,a,u,ho,hz,ha,hu,hb⟩ := h z
  obtain ⟨t,ht⟩ := j u
  refine ⟨U,a,t,ho,hz,ha,fun p hp => ⟨(ht p).1 (hu (forgetOff i p) hp).1,?_⟩,?_⟩
  · rw [(ht p).2,(hu (forgetOff i p) hp).2,Pi.mul_apply,mul_assoc]
    rfl
  · have hl : length s t = length v u ∘ forgetOff i := by
      funext p
      simp only [Function.comp_apply,length,(ht p).2,norm_mul,e]
      rw [mul_assoc,mul_left_comm]
    change Lower E U (length s t)
    rw [hl]
    exact hb.extra i hE hB (fun p => mul_pos (norm_pos_iff.mpr (vals_ne u p)) (hv p))
      (fun p hp => hc u p (hu p hp).1)

variable [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π] (μ : Z ⟶ Y)
local notation "Ω" => Off (μ.hom ⁻¹' D)

/-- The actual algebraic inclusion has the prescribed analytic coefficient
on the common interior. Neither a choice of section nor GAGA is a premise. -/
theorem Presents.pull_inclusion (i : B ⊆ μ.hom ⁻¹' D) (hD : SNC Y.π D)
    (hE : SNC Z.π (μ.hom ⁻¹' D)) (hB : IsClosed B)
    (hw : ∀ p, 0 < w p) (hv : ∀ p, 0 < v p) (hc : ∀ (u : (HolSheaf (Off B)).Rawˣ) p,
      K.RegAt p u → ContinuousAt (length v u) p)
    (ha : Presents D L A f (fun V u => Upper D V (length w u)))
    (hm : Presents B K M k (fun V u => Lower B V (length v u)))
    {T : HolLine Ω} {g : Ω → ℂ}
    (ja : FramePull (restrictMap μ D) L T 1) (jm : FramePull (forgetOff i) K T g)
    (e : ∀ p, v (forgetOff i p) = ‖g p‖ * w (restrictMap μ D p)) :
    ∃ j : (μ.hom.lineMap A).toMod.Hom M.toMod, j ≠ 0 ∧ (∀ x, Function.Injective (j x)) ∧
      ∀ p : Ω, Function.Bijective (j p.val.val.support) ∧
        vals ((Z.π.anHolMap cxPt).rawMap (ModSh.lineCoeff j)) p.val =
          f (restrictMap μ D p) / (g p * k (forgetOff i p)) := by
  have h1 := ha.pull_upper hD μ (v := w ∘ restrictMap μ D) ja
    (fun p => by rw [Pi.one_apply,norm_one,one_mul]; rfl)
  have h2 := hm.enlarge_lower i hE hB hv hc (s := w ∘ restrictMap μ D) jm e
  rw [one_mul] at h1
  exact TopIdentify.inclusion_of_lower hE (fun p => hw (restrictMap μ D p)) h1 h2

#print axioms Lower.extra
#print axioms Presents.enlarge_lower
#print axioms Presents.pull_inclusion
end Positive.Active.Deng.MetricCocycle

namespace Positive.Active
open OrderComparison Resolved TransverseOrders BoundaryDetection Deng Deng.MetricCocycle
attribute [local instance] WindowCompletion.inc SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false
namespace SheetModel
variable {O A : SchFT ℂ} {W : WindowCompletion O} {π : A ⟶ O} {m : ℕ}
  {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ W.T}, Arc μ (Set.range W.j.hom)ᶜ → Prop}
  (D : SheetModel π W.j test m)
local notation "Ω₀" => Off (D.μ.hom ⁻¹' W.edge)
local notation "α₀" => HolSheaf.map D.activeOpen D.activeHol
local notation "β₀" => HolSheaf.map D.baseOpen D.baseHol
local notation "ι₀" => HolSheaf.map D.sheetInv D.sheetInvHol
variable {L : HolLine (Off W.edge)} {K : HolLine (Off D.boundary.divisor)} {v : Off D.boundary.divisor → ℝ} {w : Off W.edge → ℝ}
    {f : Off W.edge → ℂ} {k : Off D.boundary.divisor → ℂ} {M : W.T.X.Line} {N : D.Z.X.Line}
    {g : (HolSheaf D.C.ratPt).Rawˣ}

open Deng.TopIdentify
theorem lower_inclusion (hw : ∀ p, 0 < w p) (hv : ∀ p, 0 < v p) (hc : RegularWeight K v)
    (ha : Presents W.edge L M f (fun V u => Upper W.edge V (length w u)))
    (hm : Presents D.boundary.divisor K N k (fun V u => Lower D.boundary.divisor V (length v u)))
    (e : LineBundle.principal (HolSheaf D.C.ratPt) g * (α₀).lineMap K = (β₀).lineMap L)
    (he : ∀ t, v (D.activeOpen t) = ‖vals g.val t‖ * w (D.baseOpen t)) :
    ∃ j : (D.μ.hom.lineMap M).toMod.Hom N.toMod, j ≠ 0 ∧ (∀ x, Function.Injective (j x)) ∧
      ∀ p : Ω₀, Function.Bijective (j p.val.val.support) ∧
        vals ((D.Z.π.anHolMap cxPt).rawMap (ModSh.lineCoeff j)) p.val = f (restrictMap D.μ W.edge p) /
          (vals g.val (D.sheetInv p) * k (forgetOff (Y := D.Z) (E := D.μ.hom ⁻¹' W.edge) D.boundary.subset p)) := by
  refine Presents.pull_inclusion D.μ D.boundary.subset W.snc D.full_snc D.active_snc.isClosed
    hw hv hc ha hm (D.base_frames L) (D.selected_frames e) ?_
  intro p
  have h := he (D.sheetInv p)
  rw [D.sheetInv_base,show D.activeOpen (D.sheetInv p) = forgetOff (Y := D.Z) (E := D.μ.hom ⁻¹' W.edge) D.boundary.subset p from
    Subtype.ext (D.sheetInv_active p)] at h
  exact h

#print axioms lower_inclusion
end SheetModel
end Positive.Active
end
