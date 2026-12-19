import HodgeAdapter
import PeriodHodge

/-!
# Simultaneous ranks of the Hodge commutant (Lemma 4.1)

Only a single fibre supplies the finite support. The trace of the complementary
projection rules out the appearance of new degrees, even on a noncompact base.
The argument on the commutant uses its embedding into continuous endomorphisms.
-/

noncomputable section
open Filter Topology Set Module
open Q478.Hodge Q478.Hodge.HodgeGrading
namespace Q478.Twelve.PeriodRank

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X U : Type*} [TopologicalSpace X] [AddCommGroup U] [Module ℂ U]
  [FiniteDimensional ℂ U] {x : X}

section Trace

/-- The trace is intrinsic even when the fibre is given without a norm. -/
theorem trace_proj (D : HodgeGrading ℂ U) (i : ℤ) :
    LinearMap.trace ℂ U (D.proj i) = (finrank ℂ (D.piece i) : ℂ) := by
  have hp : LinearMap.IsProj (D.piece i) (D.proj i) := by
    refine ⟨D.proj_mem i, fun v hv ↦ ?_⟩
    rw [D.proj_piece i i v hv, ite_eq_left rfl]
  exact hp.trace

/-- The rank bound puts every trace in a fixed finite subset of the complex numbers. -/
theorem trace_germ (D : X → HodgeGrading ℂ U) (i : ℤ)
    (hc : ContinuousAt (fun y ↦ LinearMap.trace ℂ U ((D y).proj i)) x) :
    ∀ᶠ y in 𝓝 x, LinearMap.trace ℂ U ((D y).proj i) = LinearMap.trace ℂ U ((D x).proj i) := by
  let S := Set.range (fun k : Fin (finrank ℂ U + 1) ↦ (k.val : ℂ))
  have hclosed : IsClosed (S \ {LinearMap.trace ℂ U ((D x).proj i)}) :=
    (Set.finite_range _).sdiff.isClosed
  filter_upwards [hc.eventually (hclosed.isOpen_compl.mem_nhds (by simp))] with y hy
  by_contra hn
  exact hy ⟨⟨⟨_, Nat.lt_succ_of_le ((D y).piece i).finrank_le⟩, (trace_proj (D y) i).symm⟩, hn⟩

/-- A partial sum with full trace exhausts the fibre. The missing summands are the
range of the complementary idempotent, whose rank must vanish. -/
theorem full_of_trace (D : HodgeGrading ℂ U) (s : Finset ℤ)
    (ht : ∑ i ∈ s, LinearMap.trace ℂ U (D.proj i) = (finrank ℂ U : ℂ)) :
    ∀ v, ∑ i ∈ s, D.proj i v = v := by
  let A := ∑ i ∈ s, D.proj i
  have ha (v : U) : A (A v) = A v := by
    have he : A v = ∑ i ∈ s, D.proj i v := LinearMap.sum_apply _ _ _
    rw [he, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [A, LinearMap.sum_apply, fun j ↦ D.proj_piece j i _ (D.proj_mem i v),
      Finset.sum_ite_eq', ite_eq_left hi]
  have hp : LinearMap.IsProj (LinearMap.ker A) (LinearMap.id - A) := by
    constructor
    · intro v
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, ha, sub_self]
    · intro v hv
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mem_ker.mp hv, sub_zero]
  have hz := hp.trace
  rw [map_sub, LinearMap.trace_id, show LinearMap.trace ℂ U A = _ from
    (map_sum (LinearMap.trace ℂ U) D.proj s).trans ht, sub_self] at hz
  have hk : LinearMap.ker A = ⊥ := Submodule.finrank_eq_zero.mp (by exact_mod_cast hz.symm)
  intro v
  rw [← LinearMap.sum_apply]
  exact (LinearMap.ker_eq_bot.mp hk) (ha v)

/-- A support found only at `x` works in a neighbourhood of `x`. -/
theorem support_germ (D : X → HodgeGrading ℂ U)
    (hc : ∀ i, ContinuousAt (fun y ↦ LinearMap.trace ℂ U ((D y).proj i)) x) :
    ∃ s : Finset ℤ, ∀ᶠ y in 𝓝 x, ∀ v, ∑ i ∈ s, (D y).proj i v = v := by
  obtain ⟨s, hs⟩ := (D x).sum_proj
  have he : ∑ i ∈ s, (D x).proj i = LinearMap.id := by
    ext v
    rw [LinearMap.sum_apply, hs, LinearMap.id_apply]
  refine ⟨s, ?_⟩
  have h := (eventually_all_finset s).mpr fun i _ ↦ trace_germ D i (hc i)
  filter_upwards [h] with y hy
  apply full_of_trace
  rw [Finset.sum_congr rfl hy, ← map_sum, he, LinearMap.trace_id]

/-- Access to the fibre through an injective linear realization suffices. -/
theorem continuousAt_trace {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (L : U →ₗ[ℂ] W) (hi : Function.Injective L)
    (P : X → U →ₗ[ℂ] U) (hc : ∀ v, ContinuousAt (fun y ↦ L (P y v)) x) :
    ContinuousAt (fun y ↦ LinearMap.trace ℂ U (P y)) x := by
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let b := Module.finBasis ℂ U
  simp only [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  have h := ((b.coord i).comp R).continuous_of_finiteDimensional.continuousAt.comp (hc (b i))
  have hRL (v : U) : R (L v) = v := DFunLike.congr_fun hR v
  simpa only [Function.comp_def, LinearMap.comp_apply, hRL, Basis.coord_apply, ContinuousAt] using h

end Trace

/-- All ranks stabilize on the same neighbourhood, including degrees outside the
initial support. No bounded weight interval is specified. -/
theorem ranks_germ (D : X → HodgeGrading ℂ U)
    (hc : ∀ i, ContinuousAt (fun y ↦ LinearMap.trace ℂ U ((D y).proj i)) x) :
    ∀ᶠ y in 𝓝 x, ∀ i, finrank ℂ ((D y).piece i) = finrank ℂ ((D x).piece i) := by
  obtain ⟨s, hs⟩ := support_germ D hc
  have hz (z : X) (h : ∀ v, ∑ i ∈ s, (D z).proj i v = v) (i : ℤ) (hi : i ∉ s) :
      (D z).piece i = ⊥ := by
    apply bot_unique
    intro v hv
    have he := h v
    simp only [fun j ↦ (D z).proj_piece j i v hv, Finset.sum_ite_eq', ite_eq_right hi] at he
    exact he.symm
  have ht := (eventually_all_finset s).mpr fun i _ ↦ trace_germ D i (hc i)
  filter_upwards [hs, ht] with y hy ht' i
  by_cases hi : i ∈ s
  · apply Nat.cast_injective (R := ℂ)
    rw [← trace_proj, ← trace_proj, ht' i hi]
  · rw [hz y hy i hi, hz x hs.self_of_nhds i hi]

section Central

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (D : X → HodgeGrading ℂ V) {H : Set (V →ₗ[ℂ] V)}
  (pres : ∀ y, ∀ h ∈ H, ∀ p v, v ∈ (D y).piece p → h v ∈ (D y).piece p)
  (hc : ∀ i v, ContinuousAt (fun y ↦ (D y).proj i v) x)

include hc in
/-- The operator on the fixed commutant varies continuously at the base point,
viewed in the ambient endomorphism space. -/
theorem continuousAt_central_proj (d : ℤ) (T : commutant H) :
    ContinuousAt (fun y ↦ LinearMap.toContinuousLinearMap
      ((((D y).centralGrading (pres y)).proj d) T).val) x := by
  obtain ⟨s, hs⟩ := support_germ D (x := x) fun i ↦
    continuousAt_trace LinearMap.id Function.injective_id (fun y ↦ (D y).proj i) (hc i)
  apply continuousAt_clm_apply.mpr
  intro v
  have hsum : ContinuousAt (fun y ↦ ∑ j ∈ s, (D y).proj (j + d) (T.val ((D y).proj j v))) x := by
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have hP : ContinuousAt (fun y ↦ LinearMap.toContinuousLinearMap ((D y).proj (j + d))) x :=
      continuousAt_clm_apply.mpr (hc (j + d))
    exact hP.clm_apply (T.val.continuous_of_finiteDimensional.continuousAt.comp (hc j v))
  exact hsum.congr_of_eventuallyEq (hs.mono fun y hy ↦
    (D y).central_proj_sum (pres y) d T s hy v)

include hc in
/-- Continuity of the trace on the restricted space, without choosing a norm on it. -/
theorem continuousAt_central_trace (d : ℤ) :
    ContinuousAt (fun y ↦ LinearMap.trace ℂ (commutant H)
      (((D y).centralGrading (pres y)).proj d)) x := by
  let L : commutant H →ₗ[ℂ] V →L[ℂ] V :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (commutant H).subtype
  have hi : Function.Injective L := fun _ _ h ↦
    Subtype.ext (LinearMap.toContinuousLinearMap.injective h)
  exact continuousAt_trace L hi _ (continuousAt_central_proj D pres hc d)

include pres hc in
/-- Lemma 4.1 at a single point of any topological base, for all integer weights. -/
theorem central_ranks_germ :
    ∀ᶠ y in 𝓝 x, ∀ d, finrank ℂ ((D y).centralPiece H d) =
      finrank ℂ ((D x).centralPiece H d) :=
  ranks_germ (fun y ↦ (D y).centralGrading (pres y)) (continuousAt_central_trace D pres hc)

include pres in
/-- The entire commutant Hodge number function is locally constant. -/
theorem central_ranks_locallyConstant (h : ∀ i v, Continuous fun y ↦ (D y).proj i v) :
    IsLocallyConstant (fun y d ↦ finrank ℂ ((D y).centralPiece H d)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  exact (central_ranks_germ D pres (x := z) (fun i v ↦ (h i v).continuousAt)).mono
    fun _ he ↦ funext he

end Central

section Positive
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive.HodgeAdapter

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {F : X → Flag M} {H : Set (V →ₗ[ℂ] V)}

/-- General positive flags need just continuity at the point and isometries stabilizing
all flags locally. No horizontality or lattice condition is used. -/
theorem flag_ranks_germ (hf : ContinuousAt F x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ T ∈ H, ∃ g : V ≃ₗ[ℂ] V, g.toLinearMap = T ∧
      (∀ v w, M.h (g v) (g w) = M.h v w) ∧ ∀ i v, g v ∈ (F y).fil i ↔ v ∈ (F y).fil i) :
    ∀ᶠ y in 𝓝 x, ∀ d, finrank ℂ ((grading (F y)).centralPiece H d) =
      finrank ℂ ((grading (F x)).centralPiece H d) := by
  classical
  let S := {y | ∀ T ∈ H, ∃ g : V ≃ₗ[ℂ] V, g.toLinearMap = T ∧
    (∀ v w, M.h (g v) (g w) = M.h v w) ∧ ∀ i v, g v ∈ (F y).fil i ↔ v ∈ (F y).fil i}
  let B := fun y ↦ if y ∈ S then F y else F x
  have he : B =ᶠ[𝓝 x] F := hs.mono fun y hy ↦ ite_eq_left (show y ∈ S from hy)
  have hb : ContinuousAt B x := hf.congr_of_eventuallyEq he
  have hp (y : X) (T : V →ₗ[ℂ] V) (hT : T ∈ H) :
      ∀ p v, v ∈ (grading (B y)).piece p → T v ∈ (grading (B y)).piece p := by
    unfold B
    split
    · next h =>
        obtain ⟨g, rfl, hg, hfix⟩ := h T hT
        exact preserves_grade _ g hg hfix
    · obtain ⟨g, rfl, hg, hfix⟩ := hs.self_of_nhds T hT
      exact preserves_grade _ g hg hfix
  have hc (i : ℤ) (v : V) : ContinuousAt (fun y ↦ (grading (B y)).proj i v) x := by
    simp only [grading_proj, ContinuousLinearMap.coe_coe, Flag.Q]
    exact (((Flag.continuous_P i).sub (Flag.continuous_P (i+1))).continuousAt.comp hb).clm_apply
      continuousAt_const
  filter_upwards [central_ranks_germ (fun y ↦ grading (B y)) hp hc, he] with y hy hey
  rwa [hey, he.self_of_nhds] at hy

end Positive

section Sections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Each homogeneous vector at `x` admits a continuous lift in its own summand.
No frame, independence, or rank bound on the individual pieces is required. -/
def PieceSections (D : X → HodgeGrading ℂ V) (x : X) : Prop :=
  ∀ i v, v ∈ (D x).piece i → ∃ s : X → V, ContinuousAt s x ∧
    (∀ᶠ y in 𝓝 x, s y ∈ (D y).piece i) ∧ s x = v

private theorem continuousAt_basis (A : X → V →L[ℂ] V)
    (b : Basis (Fin (finrank ℂ V)) ℂ V) (h : ∀ i, ContinuousAt (fun y ↦ A y (b i)) x) :
    ContinuousAt A x := by
  apply continuousAt_clm_apply.mpr
  intro v
  conv => enter [1, y, 2]; rw [← b.sum_repr v]
  simp only [map_sum, map_smul]
  exact tendsto_finsetSum _ fun i _ ↦ continuousAt_const.smul (h i)

/-- Test continuity of a family of linear operators on moving sections through each
vector. Near the identity the moving frame can be inverted continuously. -/
theorem continuousAt_of_moving (P : X → V →ₗ[ℂ] V)
    (hs : ∀ v : V, ∃ s : X → V, ContinuousAt s x ∧ s x = v ∧
      ContinuousAt (fun y ↦ P y (s y)) x) :
    ContinuousAt (fun y ↦ LinearMap.toContinuousLinearMap (P y)) x := by
  let b := Module.finBasis ℂ V
  choose s hc he hp using fun i ↦ hs (b i)
  let A : X → V →L[ℂ] V := fun y ↦ LinearMap.toContinuousLinearMap
    (b.constr ℂ (fun i ↦ s i y))
  let B := fun y ↦ LinearMap.toContinuousLinearMap (P y) * A y
  have ha (y : X) (i) : A y (b i) = s i y := b.constr_basis ℂ _ i
  have hA : ContinuousAt A x := continuousAt_basis A b fun i ↦ by simp_rw [ha]; exact hc i
  have hB : ContinuousAt B x := by
    apply continuousAt_basis B b
    intro i
    simp only [B, mul_apply_eq_comp, ha]
    exact hp i
  have h1 : A x = 1 := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    exact fun i ↦ (ha x i).trans (he i)
  have hu : IsUnit (A x) := h1.symm ▸ isUnit_one
  have hi : AnalyticAt ℂ Ring.inverse (A x) := analyticAt_inverse hu.unit
  have hev : ∀ᶠ y in 𝓝 x, IsUnit (A y) := hA (Units.isOpen.mem_nhds hu)
  apply (hB.mul (hi.continuousAt.comp hA)).congr_of_eventuallyEq
  filter_upwards [hev] with y hy
  simp only [Pi.mul_apply, B, Function.comp_apply, mul_assoc, Ring.mul_inverse_cancel _ hy, mul_one]

/-- The moving-section criterion applied to every integer spectral projection. -/
theorem PieceSections.continuousAt_proj {D : X → HodgeGrading ℂ V} (h : PieceSections D x)
    (i : ℤ) (v : V) : ContinuousAt (fun y ↦ (D y).proj i v) x := by
  suffices hP : ContinuousAt (fun y ↦ LinearMap.toContinuousLinearMap ((D y).proj i)) x from
    continuousAt_clm_apply.mp hP v
  apply continuousAt_of_moving (fun y ↦ (D y).proj i)
  intro w
  obtain ⟨s, hs⟩ := (D x).sum_proj
  choose f hc hm he using fun j ↦ h j _ ((D x).proj_mem j w)
  refine ⟨fun y ↦ ∑ j ∈ s, f j y, tendsto_finsetSum _ fun j _ ↦ hc j, ?_, ?_⟩
  · simp only [he, hs]
  · simp only [map_sum]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have heq : (fun y ↦ (D y).proj i (f j y)) =ᶠ[𝓝 x]
        (fun y ↦ if i = j then f j y else 0) :=
      (hm j).mono fun y hy ↦ (D y).proj_piece i j _ hy
    have ht : ContinuousAt (fun y ↦ if i = j then f j y else 0) x := by
      by_cases e : i = j
      · simpa only [ite_eq_left e] using hc j
      · simp only [ite_eq_right e]; exact continuousAt_const
    exact ht.congr_of_eventuallyEq heq

/-- A section criterion for simultaneous local constancy on the commutant. -/
theorem PieceSections.central_ranks {D : X → HodgeGrading ℂ V} (h : PieceSections D x)
    {H : Set (V →ₗ[ℂ] V)}
    (pres : ∀ y, ∀ g ∈ H, ∀ i v, v ∈ (D y).piece i → g v ∈ (D y).piece i) :
    ∀ᶠ y in 𝓝 x, ∀ d, finrank ℂ ((D y).centralPiece H d) =
      finrank ℂ ((D x).centralPiece H d) :=
  central_ranks_germ D pres h.continuousAt_proj

end Sections

section Charts

open LegendreProduct LegendreProduct.PolarizedOrbit PeriodLocal PeriodFrames PeriodHodge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
  {n : ℕ} {f : E → PeriodTarget n} (P : Patches (flags f) S)

/-- For the polarized period domain, lift degree one analytically and degree zero by
complex conjugation. The latter sections need only be continuous. -/
theorem sections_of_period {F : E → PeriodDomain n} {z : E} (h : SectionsAt F z) :
    PieceSections (fun y ↦ grading (F y)) z := by
  have h₁ (v : Space n) (hv : v ∈ (grading (F z)).piece 1) :
      ∃ s : E → Space n, ContinuousAt s z ∧
        (∀ᶠ y in 𝓝 z, s y ∈ (grading (F y)).piece 1) ∧ s z = v := by
    obtain ⟨s, ha, hm, he⟩ := h 1 v hv
    exact ⟨s, ha.continuousAt, hm, he⟩
  intro i v hv
  by_cases e : i = 1
  · subst i; exact h₁ v hv
  by_cases e' : i = 0
  · subst i
    have hi : realStructure (realStructure v) = v := by
      funext j; simp [realStructure, WeightOne.bar]
    obtain ⟨s, ha, hm, he⟩ := h₁ _ ((grading_conj (F z) (realStructure v)).mp (hi.symm ▸ hv))
    have hc : Continuous (realStructure : Space n → Space n) := by
      unfold realStructure WeightOne.bar
      fun_prop
    refine ⟨realStructure ∘ s, hc.continuousAt.comp ha, ?_, ?_⟩
    · exact hm.mono fun y hy ↦ (grading_conj (F y) _).mpr hy
    · rw [Function.comp_apply, he, hi]
  · simp [grading, e, e'] at hv
    exact ⟨fun _ ↦ 0, continuousAt_const, Eventually.of_forall fun _ ↦ zero_mem _, hv.symm⟩

/-- No extra continuity, rank, or bounded-support hypothesis on a period patch. -/
theorem chart_ranks (i a b : S) (ha : a ∈ P.U i) (hb : b ∈ P.U i) (d : ℤ) :
    finrank ℂ ((chartGrading P i a ha).piece d) =
      finrank ℂ ((chartGrading P i b hb).piece d) := by
  let D := fun y : P.U i ↦ grading (P.f i y.val)
  have hc (j : ℤ) (v : Space n) : Continuous fun y ↦ (D y).proj j v := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hs := ((flags_sol_iff f).mp (P.sol i y.val y.property)).1
    have ht : Continuous (fun z : P.U i ↦ z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((sections_of_period hs).continuousAt_proj j v).comp
      (f := fun z : P.U i ↦ z.val.val) (ht.continuousAt (x := y))
  have hr := central_ranks_locallyConstant D (H := operators P i)
    (fun y ↦ preserves P i y.val y.property) hc
  let _ : PreconnectedSpace (P.U i) := isPreconnected_iff_preconnectedSpace.mp (P.conn i).2
  exact congrFun (hr.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩) d

variable [CompleteSpace E]

/-- The flat coordinates identify the actual stalk summand with the chart summand. -/
theorem stalk_rank_eq_chart (i a : S) (ha : a ∈ P.U i) (d : ℤ) :
    finrank ℂ ((stalkGrading P i a ha).piece d) =
      finrank ℂ ((chartGrading P i a ha).piece d) :=
  ((flat P i a ha).ofSubmodule' ((chartGrading P i a ha).piece d)).finrank_eq

/-- On the base itself, use the distinguished chart of each point. The overlap lemma
makes the entire function independent of chart changes. -/
theorem stalk_ranks_locallyConstant {R N : Type} [TopologicalSpace R] [AddCommGroup N] [Module ℝ N]
    {s t : R → S} {e : S → R} {m : Positive.TransportAdapter.Composition s t}
    (C : FrameCover (integralSp n) (RealSpace n) N P.U P.f s t e m) :
    IsLocallyConstant (fun a : S ↦ fun d ↦ finrank ℂ ((stalkGrading P a a (P.mem a)).piece d)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  filter_upwards [(P.op a).eventually_mem (P.mem a)] with b hb
  funext d
  rw [piece_independent P C b b a (P.mem b) hb d, stalk_rank_eq_chart, stalk_rank_eq_chart]
  exact chart_ranks P a b a hb (P.mem a) d

/-- On a connected base the identity groupoid supplies the required frames. -/
theorem stalk_ranks [PreconnectedSpace S] (a b : S) (d : ℤ) :
    finrank ℂ ((stalkGrading P a a (P.mem a)).piece d) =
      finrank ℂ ((stalkGrading P b b (P.mem b)).piece d) := by
  obtain ⟨C⟩ := P.exists_frames (RealSpace n) (.identity (flags f) P.baseOpen) continuous_id
    (fun _ ↦ rfl) (fun _ ↦ rfl) (units S) (fun _ h _ hn ↦ h.eq_univ hn) a
  exact congrFun ((stalk_ranks_locallyConstant P C).apply_eq_of_preconnectedSpace a b) d

end Charts

/-- The rank of an upper step is the sum of the corresponding spectral ranks. -/
theorem step_rank_sum (D : HodgeGrading ℂ U) (s : Finset ℤ)
    (hs : ∀ v, ∑ i ∈ s, D.proj i v = v) (r : ℤ) :
    (finrank ℂ (D.step r) : ℂ) = ∑ i ∈ s with r ≤ i, (finrank ℂ (D.piece i) : ℂ) := by
  let A := ∑ i ∈ s with r ≤ i, D.proj i
  have hp : LinearMap.IsProj (D.step r) A := by
    constructor
    · intro v
      unfold A
      rw [LinearMap.sum_apply]
      exact (D.step r).sum_mem fun i hi ↦
        D.piece_le_step (Finset.mem_filter.mp hi).2 (D.proj_mem i v)
    · intro v hv
      unfold A
      rw [LinearMap.sum_apply]
      refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ s) ?_) (hs v)
      intro i hi hri
      exact D.proj_below (lt_of_not_ge fun h ↦ hri (Finset.mem_filter.mpr ⟨hi, h⟩)) hv
  rw [← hp.trace]
  simp only [A, map_sum, trace_proj]

private theorem enlarge {V : Type*} [AddCommGroup V] [Module ℂ V] (B : HodgeGrading ℂ V)
    (a b : Finset ℤ) (hab : a ⊆ b) (ha : ∀ v, ∑ i ∈ a, B.proj i v = v) (v : V) :
    ∑ i ∈ b, B.proj i v = v := by
  refine (Finset.sum_subset hab ?_).symm.trans (ha v)
  intro i _ hi
  have he := ha (B.proj i v)
  simp only [fun j ↦ B.proj_piece j i _ (B.proj_mem i v), Finset.sum_ite_eq',
    ite_eq_right hi] at he
  exact he.symm

/-- Even different underlying spaces can be compared. Equality of all Hodge numbers
forces equality of all filtration ranks without a shared support assumption. -/
theorem step_rank_eq {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (D : HodgeGrading ℂ U) (G : HodgeGrading ℂ W)
    (h : ∀ i, finrank ℂ (D.piece i) = finrank ℂ (G.piece i)) (r : ℤ) :
    finrank ℂ (D.step r) = finrank ℂ (G.step r) := by
  obtain ⟨s, hs⟩ := D.sum_proj
  obtain ⟨t, ht⟩ := G.sum_proj
  apply Nat.cast_injective (R := ℂ)
  rw [step_rank_sum D (s ∪ t) (enlarge D s (s ∪ t) Finset.subset_union_left hs),
    step_rank_sum G (s ∪ t) (enlarge G t (s ∪ t) Finset.subset_union_right ht)]
  simp only [h]

/-- A single neighbourhood works for all graded and filtered commutant ranks,
with the filtration written in terms of the original Hom filtration. -/
theorem central_filtered_ranks_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (D : X → HodgeGrading ℂ V) {H : Set (V →ₗ[ℂ] V)}
    (pres : ∀ y, ∀ g ∈ H, ∀ i v, v ∈ (D y).piece i → g v ∈ (D y).piece i)
    (hs : PieceSections D x) :
    ∀ᶠ y in 𝓝 x, ∀ d, finrank ℂ ((D y).centralPiece H d) =
      finrank ℂ ((D x).centralPiece H d) ∧
      finrank ℂ ((endStep (D y).step d).comap (commutant H).subtype) =
      finrank ℂ ((endStep (D x).step d).comap (commutant H).subtype) := by
  filter_upwards [hs.central_ranks pres] with y hy d
  refine ⟨hy d, ?_⟩
  rw [← (D y).centralGrading_step (pres y), ← (D x).centralGrading_step (pres x)]
  exact step_rank_eq _ _ hy d

end Q478.Twelve.PeriodRank
