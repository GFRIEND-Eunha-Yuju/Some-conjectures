import DengPullPresent
import DengAdaptedExtra

/-! # Extending a comparison over a ramified cover, including inactive divisors

A comparison on the common open transports the *target* adapted frame and
only the upper estimate of the *source*. It need not be invertible along the
boundary. Descent gives a single algebraic section nonvanishing at every
complex point off the full inverse boundary, with specified analytic values.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
namespace Positive.Active.Deng.MetricCocycle
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false
variable {Y Z : SchFT ℂ} {D : Set Y.X} {B E : Set Z.X} {A : Y.X.Line} {M : Z.X.Line}
    {L : HolLine (Off D)} {K : HolLine (Off B)} {w : Off D → ℝ} {v : Off B → ℝ}
    {f : Off D → ℂ} {k : Off B → ℂ}

theorem Presents.enlarge (i : B ⊆ E) (hE : SNC Z.π E) (hB : SNC Z.π B)
    (hv : ∀ p, 0 < v p) (hc : ∀ (u : (HolSheaf (Off B)).Rawˣ) p,
      K.RegAt p u → ContinuousAt (length v u) p)
    (h : Presents B K M k (fun V u => Adapted B V (length v u)))
    {T : HolLine (Off E)} {g : Off E → ℂ} {s : Off E → ℝ}
    (j : FramePull (forgetOff i) K T g) (e : ∀ p, v (forgetOff i p) = ‖g p‖ * s p) :
    Presents E T M (g * (k ∘ forgetOff i)) (fun V u => Adapted E V (length s u)) := by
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
    change Adapted E U (length s t)
    rw [hl]
    exact hb.extra i hE hB (fun p => mul_pos (norm_pos_iff.mpr (vals_ne u p)) (hv p))
      (fun p hp => hc u p (hu p hp).1)

variable [Smooth Z.π] [IsProjective Z.π] (μ : Z ⟶ Y)
local notation "Ω" => Off (μ.hom ⁻¹' D)

/-- The initial map, in the original gauges. Nonvanishing on the common open
is stronger than the existence of a section of the indicated line. -/
theorem Presents.descend_comparison (i : B ⊆ μ.hom ⁻¹' D) (hD : SNC Y.π D)
    (hE : SNC Z.π (μ.hom ⁻¹' D)) (hB : SNC Z.π B)
    (hw : ∀ p, 0 < w p) (hv : ∀ p, 0 < v p) (hc : ∀ (u : (HolSheaf (Off B)).Rawˣ) p,
      K.RegAt p u → ContinuousAt (length v u) p)
    (ha : Presents D L A f (fun V u => Upper D V (length w u)))
    (hm : Presents B K M k (fun V u => Adapted B V (length v u)))
    {T : HolLine Ω} {g : Ω → ℂ}
    (ja : FramePull (restrictMap μ D) L T 1) (jm : FramePull (forgetOff i) K T g)
    (e : ∀ p, v (forgetOff i p) = ‖g p‖ * w (restrictMap μ D p)) :
    ∃ a : Z.X.Raw, (M / μ.hom.lineMap A).Reg a ∧ ∀ p : Ω, IsUnit (a p.val.val.support) ∧
      vals ((Z.π.anHolMap cxPt).rawMap a) p.val = f (restrictMap μ D p) / (g p * k (forgetOff i p)) := by
  have h1 := ha.pull_upper hD μ (v := w ∘ restrictMap μ D) ja
    (fun p => by rw [Pi.one_apply,norm_one,one_mul]; rfl)
  have h2 := hm.enlarge i hE hB hv hc (s := w ∘ restrictMap μ D) jm e
  obtain ⟨s,⟨hs,he⟩,_⟩ := Presents.compare hE (fun p => hw (restrictMap μ D p)) h1 h2
  obtain ⟨a,hr,eq⟩ := ProlongSection.descend _ s hs
  refine ⟨a,hr,fun p => ⟨?_,?_⟩⟩
  · apply isUnit_alg Z cxPt _ p.val (specializes_refl _) hr
    rw [eq]; exact vals_isUnit.mp (by rw [he p]; exact div_ne_zero (h1.ne p) (h2.ne p))
  · rw [eq,he p,one_mul]; rfl

#print axioms Presents.enlarge
#print axioms Presents.descend_comparison
end Positive.Active.Deng.MetricCocycle
end
