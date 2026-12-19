import DengGrowth
import DivisorArc
import OAI.NumberTheory.Transcendence.Geo.Ideal.Power

/-! # Growth and genuine reduced boundary equations

On the complex points of a pair, compare an equation for the whole reduced
inverse image with the pullback of the downstairs equation. At crossings,
finite generation and equality of the two supports yield a uniform power.
The coefficient in the resulting identity is regular, not necessarily a unit.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng
variable {Z Y : SchFT ℂ} {μ : Z ⟶ Y} {E : Set Y.X}

/-- Punctured neighbourhood, removing the specified divisor only. -/
def away (E : Set Y.X) (y : Y.ratPt) : Filter Y.ratPt :=
  𝓝[{z : Y.ratPt | z.val.support ∉ E}] y

/-- A germ of an equation in the actual structure sheaf. -/
structure Equation (E : Set Y.X) (y : Y.ratPt) where
  a : Y.X.Raw
  regular : Y.X.RegAt y.val.support a
  gen : (boundaryIdeal E).stalk y.val.support = Ideal.span {a y.val.support}

variable {y : Y.ratPt} {z : Z.ratPt}

theorem equation_exists (h : (boundaryIdeal E).IsCartier) (y : Y.ratPt) :
    Nonempty (Equation E y) := by
  obtain ⟨u,_,hu⟩ := h.exists_stalk y.val.support
  obtain ⟨a,ha,he⟩ := Y.X.exists_regAt u
  exact ⟨⟨a,ha,by rw [he]; exact hu⟩⟩

def Equation.radius (e : Equation E y) (p : Y.ratPt) : ℝ := ‖p.val.eval e.a‖

theorem Equation.pos (e : Equation E y) (hc : IsClosed E) :
    ∀ᶠ p in away E y, 0 < e.radius p := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have he := ((boundaryIdeal E).fg.fgAt y.val.support).eventually_eq
    (fgAt_span_singleton e.regular) e.gen
  have ht : Tendsto (fun p : Y.ratPt => p.val.support) (away E y) (𝓝 y.val.support) :=
    ((Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto y).mono_left
      nhdsWithin_le_nhds
  filter_upwards [ht.eventually he,show ∀ᶠ p in away E y, p.val.support ∉ E from
    self_mem_nhdsWithin] with p hp hn
  rw [Equation.radius,norm_pos_iff,p.val.eval_ne_zero_iff]
  by_contra hu
  apply hn
  rw [← mem_support_boundaryIdeal hc,mem_support_iff_stalk_ne_top,hp]
  exact fun h => hu (Ideal.span_singleton_eq_top.mp h)

theorem away_map (μ : Z ⟶ Y) (E : Set Y.X) (z : Z.ratPt) :
    Tendsto μ.pt (away (μ.hom ⁻¹' E) z) (away E (μ.pt z)) :=
  ((μ.continuous_pt _).continuousWithinAt).tendsto_nhdsWithin fun _ h => h

/-- Opposite to the ramification inequality. The exponent can be chosen
independently of the centre and of the local frames. -/
theorem reduced_power (μ : Z ⟶ Y) (hc : IsClosed E) :
    ∃ N : ℕ, 0 < N ∧ boundaryIdeal (μ.hom ⁻¹' E) ^ N ≤ (boundaryIdeal E).comap μ.hom := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  have hs : ((boundaryIdeal E).comap μ.hom).support ≤
      (boundaryIdeal (μ.hom ⁻¹' E)).support := by
    rw [support_comap]
    intro p hp
    exact (mem_support_boundaryIdeal (hc.preimage μ.hom.continuous)).mpr
      ((mem_support_boundaryIdeal hc).mp hp)
  obtain ⟨n,hn⟩ := (boundaryIdeal (μ.hom ⁻¹' E)).fg.exists_pow_le hs
  refine ⟨n+1,Nat.succ_pos _,le_trans ?_ hn⟩
  rw [le_iff_stalk]
  intro p
  rw [stalk_pow,stalk_pow]
  exact Ideal.pow_le_pow_right (Nat.le_succ n)

theorem Equation.local_bound (a : Equation E (μ.pt z)) (b : Equation (μ.hom ⁻¹' E) z)
    {N : ℕ} (h : boundaryIdeal (μ.hom ⁻¹' E) ^ N ≤ (boundaryIdeal E).comap μ.hom) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 z, b.radius p ^ N ≤ C * a.radius (μ.pt p) := by
  have hi : (boundaryIdeal (μ.hom ⁻¹' E) ^ N).stalk z.val.support ≤
      ((boundaryIdeal E).comap μ.hom).stalk z.val.support := by
    rw [le_iff_stalk] at h
    exact h z.val.support
  have ha : (boundaryIdeal E).stalk (μ.hom z.val.support) =
      Ideal.span {a.a (μ.hom z.val.support)} := a.gen
  rw [stalk_pow,b.gen,Ideal.span_singleton_pow,stalk_comap,ha,Ideal.map_span,
      Set.image_singleton,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton] at hi
  obtain ⟨u,hu⟩ := hi
  obtain ⟨c,hc,he⟩ := Z.X.exists_regAt u
  have hr : Z.X.RegAt z.val.support (b.a ^ N) :=
    (Z.X.regAtSubring z.val.support).pow_mem b.regular N
  have hs := hr.eventuallyEq ((a.regular.map μ.hom z.val.support).mul hc)
    (by rw [Pi.pow_apply,Pi.mul_apply,he]; exact hu)
  have ht : Tendsto (fun p : Z.ratPt => p.val.support) (𝓝 z) (𝓝 z.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto z
  have hct : ContinuousAt (fun p : Z.ratPt => ‖p.val.eval c‖) z :=
    (hc.holAt_eval.continuousAt.comp continuousAt_subtype_val).norm
  refine ⟨‖z.val.eval c‖ + 1,by positivity,?_⟩
  filter_upwards [ht.eventually hs, hct.tendsto.eventually_lt_const (lt_add_one _)] with p hp hcp
  have eq : (p.val.eval b.a) ^ N = (μ.pt p).val.eval a.a * p.val.eval c := by
    change (p.val.eval b.a) ^ N = (μ.hom.pt p.val).eval a.a * p.val.eval c
    rw [Scheme.pt.eval_pt,← map_pow,← map_mul]
    exact congrArg p.val.evalOs hp
  rw [Equation.radius,← norm_pow,eq,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hcp.le (norm_nonneg _)

#print axioms reduced_power
#print axioms Equation.local_bound
#print axioms Equation.pos
end Positive.Active.Deng
end
