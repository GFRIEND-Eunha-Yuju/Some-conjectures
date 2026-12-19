import PolarizedMetric

/-!
# Pointwise Griffiths curvature of polarized period charts

The adjoint `adj` is for the fixed indefinite polarization. On a degree minus
one arrow its negative gives the adjoint for the positive Hodge metric. We
use the conjugate-linear argument first. All indices are integers and the
endpoints of the filtration are retained in the telescoping identities.
-/
noncomputable section
open Filter Topology Set Module
open scoped TensorProduct ComplexConjugate
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Positive.HodgeAdapter Positive.PeriodDifferential Positive.TransportAdapter
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Q478.Twelve.PolarizedCurvature
open PeriodFrames PolarizedFrames CentralPolarization PolarizedDifferential PolarizedDetection
  PolarizedMetric

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}

section Trace

/-- The algebraic curvature endomorphism with the polarization sign. -/
def bracket (M : Model V) (A B : End ℂ V) : End ℂ V :=
  B.comp (adj M A) - (adj M A).comp B

/-- Move the commutator across the trace pairing. -/
theorem trace_bracket_comp (M : Model V) (A B L : End ℂ V) :
    LinearMap.trace ℂ V ((bracket M A B).comp L) = -pair M A (B.comp L - L.comp B) := by
  unfold bracket pair
  rw [LinearMap.sub_comp, map_sub]
  have hcyc : LinearMap.trace ℂ V ((B.comp (adj M A)).comp L) =
      LinearMap.trace ℂ V ((adj M A).comp (L.comp B)) := by
    calc
      _ = LinearMap.trace ℂ V (B.comp ((adj M A).comp L)) := by rw [LinearMap.comp_assoc]
      _ = LinearMap.trace ℂ V (((adj M A).comp L).comp B) :=
        LinearMap.trace_comp_comm' ((adj M A).comp L) B
      _ = LinearMap.trace ℂ V ((adj M A).comp (L.comp B)) := by rw [LinearMap.comp_assoc]
  rw [LinearMap.comp_sub, map_sub, hcyc, LinearMap.comp_assoc]
  abel

theorem trace_bracket (M : Model V) (A B : End ℂ V) :
    LinearMap.trace ℂ V (bracket M A B) = 0 := by
  rw [bracket, map_sub, LinearMap.trace_comp_comm', sub_self]

variable (H : Flag M)

/-- Compression to `Fᵖ` in the ambient vector space. -/
def stepTrace (R : End ℂ V) (p : ℤ) : ℂ :=
  LinearMap.trace ℂ V (R.comp (H.P p).toLinearMap)

/-- Compression to the orthogonal grade `Eᵖ`. -/
def gradeTrace (R : End ℂ V) (p : ℤ) : ℂ :=
  LinearMap.trace ℂ V (R.comp (H.Q p).toLinearMap)

/-- Source block of an endomorphism. -/
def block (p : ℤ) (A : End ℂ V) : End ℂ V := A.comp (H.Q p).toLinearMap

theorem gradeTrace_sub (R : End ℂ V) (p : ℤ) :
    gradeTrace H R p = stepTrace H R p - stepTrace H R (p+1) := by
  change LinearMap.trace ℂ V (R.comp ((H.P p).toLinearMap - (H.P (p+1)).toLinearMap)) = _
  rw [LinearMap.comp_sub, map_sub]
  rfl

theorem sum_gradeTrace_Icc (R : End ℂ V) {a b : ℤ} (hab : a ≤ b) :
    ∑ p ∈ Finset.Icc a b, gradeTrace H R p = stepTrace H R a - stepTrace H R (b+1) := by
  simp only [gradeTrace_sub]
  exact tele_Icc hab (stepTrace H R)

theorem stepTrace_hi (R : End ℂ V) : stepTrace H R (M.hi+1) = 0 := by
  simp [stepTrace, H.P_hi]

theorem stepTrace_lo (R : End ℂ V) : stepTrace H R M.lo = LinearMap.trace ℂ V R := by
  rw [stepTrace,H.P_lo]
  rfl

theorem sum_gradeTrace (R : End ℂ V) :
    ∑ p ∈ M.steps, gradeTrace H R p = LinearMap.trace ℂ V R := by
  rw [Model.steps, sum_gradeTrace_Icc H R M.le, stepTrace_lo, stepTrace_hi, sub_zero]

/-- Discrete summation by parts, with the lower boundary term made explicit. -/
theorem weighted_gradeTrace (R : End ℂ V) (c : ℤ → ℂ) :
    ∑ p ∈ M.steps, c p * gradeTrace H R p =
      (∑ p ∈ M.steps, (c p - c (p-1)) * stepTrace H R p) +
        c (M.lo-1) * LinearMap.trace ℂ V R := by
  have ht := tele_Icc M.le (fun i ↦ c (i-1) * stepTrace H R i)
  simp only [add_sub_cancel_right, stepTrace_lo, stepTrace_hi, mul_zero, sub_zero] at ht
  rw [Model.steps, ← ht, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [gradeTrace_sub]
  ring

theorem P_on_grade (p : ℤ) {j : ℤ} {w : V} (hw : w ∈ H.grade j) :
    H.P p w = if p ≤ j then w else 0 := by
  split
  · exact H.P_eq (H.pos.anti ‹p ≤ j› hw.1)
  · exact P_above_grade H hw (by omega)

/-- A lowering arrow crosses exactly one step boundary. -/
theorem crossing {B : End ℂ V} (hB : OfDegree H (-1) B) (p : ℤ) :
    B.comp (H.P p).toLinearMap - (H.P p).toLinearMap.comp B = block H p B := by
  apply (grading H).ext_on_pieces
  intro j w hw
  have hw' : w ∈ H.grade j := hw
  have hb : B w ∈ H.grade (j-1) := hB j w hw'
  change B (H.P p w) - H.P p (B w) = B (H.Q p w)
  rw [P_on_grade H p hw', P_on_grade H p hb, Q_on_grade H p hw']
  split_ifs <;> first | omega | simp

theorem sum_blocks (B : End ℂ V) : ∑ p ∈ M.steps, block H p B = B := by
  apply LinearMap.ext
  intro w
  rw [LinearMap.sum_apply]
  change ∑ p ∈ M.steps, B (H.Q p w) = B w
  rw [← map_sum, H.sum_Q]

theorem block_degree {B : End ℂ V} {d : ℤ} (hB : OfDegree H d B) (p : ℤ) :
    OfDegree H d (block H p B) := by
  intro j w hw
  change B (H.Q p w) ∈ _
  rw [Q_on_grade H p hw]
  split
  · exact hB j w hw
  · rw [map_zero]; exact zero_mem _

theorem adj_block (p : ℤ) (A : End ℂ V) :
    adj M (block H p A) = (H.Q p).toLinearMap.comp (adj M A) := by
  apply LinearMap.ext
  intro w
  apply M.ext_left
  intro y
  rw [adj_h]
  change M.h w (A (H.Q p y)) = M.h (H.Q p (adj M A w)) y
  rw [← adj_h, Flag.Q]
  simp only [sub_apply, map_sub, LinearMap.sub_apply, H.P_symm]

theorem pair_block (p : ℤ) (A B : End ℂ V) :
    pair M (block H p A) (block H p B) = pair M A (block H p B) := by
  have he : (block H p B).comp (H.Q p).toLinearMap = block H p B := by
    apply LinearMap.ext
    intro w
    change B (H.Q p (H.Q p w)) = B (H.Q p w)
    rw [Q_on_grade H p (H.Q_mem p w), ite_eq_left rfl]
  unfold pair
  rw [adj_block, LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.comp_assoc, he]

theorem stepTrace_bracket (A : End ℂ V) {B : End ℂ V} (hB : OfDegree H (-1) B) (p : ℤ) :
    stepTrace H (bracket M A B) p = -pair M (block H p A) (block H p B) := by
  rw [stepTrace, trace_bracket_comp, crossing H hB, pair_block]

theorem sum_stepTrace_bracket (A : End ℂ V) {B : End ℂ V} (hB : OfDegree H (-1) B) :
    ∑ p ∈ M.steps, stepTrace H (bracket M A B) p = -pair M A B := by
  simp only [stepTrace, trace_bracket_comp, crossing H hB, pair, Finset.sum_neg_distrib]
  rw [← map_sum]
  have hs : ∑ p ∈ M.steps, (adj M A).comp (block H p B) =
      (adj M A).comp B := by
    ext w
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    have hblock : (∑ p ∈ M.steps, block H p B w) = B w := by
      simpa only [LinearMap.sum_apply] using
        congrArg (fun T : End ℂ V => T w) (sum_blocks H B)
    calc
      _ = (adj M A) (∑ p ∈ M.steps, block H p B w) := by rw [map_sum]
      _ = (adj M A) (B w) := congrArg (adj M A) hblock
  rw [hs]

/-- Griffiths weights can be translated by any constant without changing the trace. -/
theorem griffiths_trace (A : End ℂ V) {B : End ℂ V} (hB : OfDegree H (-1) B) (c : ℂ) :
    ∑ p ∈ M.steps, ((p : ℂ) - c) * gradeTrace H (bracket M A B) p = -pair M A B := by
  rw [weighted_gradeTrace H _ (fun p ↦ (p : ℂ) - c), trace_bracket, mul_zero, add_zero,
    ← sum_stepTrace_bracket H A hB]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  push_cast
  ring

end Trace

section HorizontalPeriodChart

variable {F : E → Flag M} {x : E}

/-- The weighted graded trace of the commutator is the negative Hodge norm
of the actual degree-minus-one period differential. The index shift is
arbitrary, so this identity is independent of the choice of Tate origin. -/
theorem period_griffiths_trace (u : E) (c : ℂ) :
    ∑ p ∈ M.steps, ((p : ℂ) - c) *
      gradeTrace (F x) (bracket M (lowering F x u) (lowering F x u)) p =
      -pair M (lowering F x u) (lowering F x u) := by
  exact griffiths_trace (F x) (lowering F x u)
    (lowering_degree F x u) c

/-- A horizontal period-chart immersion has strictly positive pointwise
Griffiths trace curvature in every nonzero tangent direction. -/
theorem period_griffiths_positive
    (h : Horizontal (fun y ↦ (F y).fil) x)
    (hi : Function.Injective (fderiv ℂ (fun y ↦ (F x).chart (F y)) x))
    (u : E) (hu : u ≠ 0) (c : ℂ) :
    0 < (∑ p ∈ M.steps, ((p : ℂ) - c) *
      gradeTrace (F x) (bracket M (lowering F x u) (lowering F x u)) p).re := by
  have hlow : Function.Injective (lowering F x) :=
    (lowering_injective_iff h (B := F x) (Flag.mem_hood (F x))).2 hi
  have hne : lowering F x u ≠ 0 := by
    intro hz
    exact hu (hlow (by simp [hz]))
  have hp := pair_pos (M := M) (F := F x) (d := -1)
    (T := lowering F x u) (lowering_degree F x u) hne
  have hs : sg (-1) = -1 := by norm_num [sg]
  rw [period_griffiths_trace]
  have hp' : 0 < -(pair M (lowering F x u) (lowering F x u)).re := by
    simpa [hs] using hp
  simpa using hp'

end HorizontalPeriodChart

section PatchMetric

open AlgebraicGeometry Positive.Active.Higgs

variable {W G Y Z B : Type} [AddCommGroup W] [Module ℝ W] [Group G]
  [MulAction G Y] [DistribMulAction G W] [SMulCommClass G ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V}
  (D : Datum b G Y M) {L : PeriodLocal.Model E G Y Z B} {S : Set E}
  (P : Patches L S) [CompleteSpace E] [CompleteSpace Z] [Countable G]
  (i x : S) (hx : x ∈ P.U i)
  (h : Horizontal (original D P i) x.val)

/-- On the actual polarized period patches, the integer-weighted graded
commutator trace is exactly the previously constructed Hodge metric. -/
theorem patch_metric_curvature_trace
    (h : Horizontal (original D P i) x.val) (u : E) (c : ℂ) :
    ∑ p ∈ M.steps, ((p : ℂ) - c) *
      gradeTrace (flags D P i x.val)
        (bracket M (lowering (flags D P i) x.val u)
          (lowering (flags D P i) x.val u)) p =
      metric D P i x hx u u := by
  rw [period_griffiths_trace]
  rw [PolarizedMetric.metric_trace D P i x hx h]
  rfl


end PatchMetric

end Q478.Twelve.PolarizedCurvature
