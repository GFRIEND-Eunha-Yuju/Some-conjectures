import PositiveFlagImmLift
import Q478.HodgeVariation

/-!
# From the positive period lift to the centralizer (Lemma 4.1 and §4.2)

Use the actual positive flags, graph coordinates, horizontal lifts and infinitesimal
kernel of `MumfordTate.H.VHS`. All constructions here are on one complex chart.
-/

noncomputable section
open Filter Topology Module
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading

namespace Positive.HodgeAdapter

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Model V}

section Grading

variable (B : Flag M)

theorem P_above_grade {p i : ℤ} {v : V} (hv : v ∈ B.grade p) (hi : p < i) :
    B.P i v = 0 := by
  refine B.eq_of_h (B.P_mem _ _) (zero_mem _) fun w hw ↦ ?_
  rw [B.h_P _ hw, map_zero]
  exact hv.2 w (B.pos.anti (show p + 1 ≤ i by omega) hw)

theorem Q_on_grade (i : ℤ) {p : ℤ} {v : V} (hv : v ∈ B.grade p) :
    B.Q i v = if i = p then v else 0 := by
  change B.P i v - B.P (i+1) v = _
  rcases lt_trichotomy i p with h | rfl | h
  · rw [B.P_eq (B.pos.anti h.le hv.1), B.P_eq (B.pos.anti (show i+1 ≤ p by omega) hv.1),
      sub_self, ite_eq_right h.ne]
  · rw [B.P_eq hv.1, P_above_grade B hv (by omega), sub_zero, ite_eq_left rfl]
  · rw [P_above_grade B hv h, P_above_grade B hv (by omega), sub_self, ite_eq_right h.ne']

/-- The degree operator uses the orthogonal splitting supplied by flag positivity. -/
def grading : HodgeGrading ℂ V where
  piece := B.grade
  degree := ∑ i ∈ M.steps, (i : ℂ) • (B.Q i).toLinearMap
  homogeneous p v hv := by
    rw [LinearMap.sum_apply]
    calc
      _ = ∑ i ∈ M.steps, (p : ℂ) • B.Q i v := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (i : ℂ) • B.Q i v = _
        rw [Q_on_grade B i hv]
        split
        · subst i; rfl
        · rw [smul_zero, smul_zero]
      _ = _ := by rw [← Finset.smul_sum, B.sum_Q]
  decompose v := ⟨M.steps, fun i ↦ B.Q i v, fun i _ ↦ B.Q_mem i v, (B.sum_Q v).symm⟩

theorem grading_proj (i : ℤ) : (grading B).proj i = (B.Q i).toLinearMap := by
  apply (grading B).ext_on_pieces
  intro p v hv
  exact ((grading B).proj_piece i p v hv).trans (Q_on_grade B i hv).symm

/-- Recover the given filtration exactly, including the indices outside `M.steps`. -/
theorem grading_step : (grading B).step = B.fil := by
  funext p
  apply le_antisymm
  · exact iSup_le fun i ↦ iSup_le fun hi ↦
      (show (grading B).piece i ≤ B.fil i from inf_le_left).trans (B.pos.anti hi)
  · intro v hv
    rw [← B.sum_Q v]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : p ≤ i
    · exact (grading B).piece_le_step hi (B.Q_mem i v)
    · change B.P i v - B.P (i+1) v ∈ _
      rw [B.P_eq (B.pos.anti (show i ≤ p by omega) hv),
        B.P_eq (B.pos.anti (show i+1 ≤ p by omega) hv), sub_self]
      exact zero_mem _

omit [FiniteDimensional ℂ V] in
/-- An isometry stabilizing the filtration preserves the orthogonal Hodge summands. -/
theorem preserves_grade (g : V ≃ₗ[ℂ] V) (hg : ∀ v w, M.h (g v) (g w) = M.h v w)
    (hfix : ∀ i v, g v ∈ B.fil i ↔ v ∈ B.fil i) (p : ℤ) (v : V) (hv : v ∈ B.grade p) :
    g v ∈ B.grade p := by
  refine ⟨(hfix _ _).mpr hv.1, ?_⟩
  intro w hw
  obtain ⟨u, rfl⟩ := g.surjective w
  exact (hg u v).trans (hv.2 u ((hfix _ _).mp hw))

end Grading

section Horizontal

variable {F : E → Flag M} {x : E}

/-- `Horizontal.lift` only asks for one good lift of each vector. In a positive
flag chart, the graph formula implies transversality for *every* analytic section. -/
theorem all_sections (h : Horizontal (fun y ↦ (F y).fil) x) :
    HorizontalAt (fun y ↦ (F y).fil) x := by
  intro u p s ha hm
  have hs : IsSection (fun y ↦ (F y).fil) x p s := ⟨ha, hm⟩
  have hd := h.fderiv_graph_mem (F x).mem_hood p (s x) u
  rw [← h.fderiv_graph_apply (F x).mem_hood,
    h.fderiv_graph_of_section (F x).mem_hood hs u (s x) rfl] at hd
  have ht := add_mem hd ((F x).pos.anti (show p-1 ≤ p by omega)
    ((F x).graph_mem (F x) p (fderiv ℂ s x u)))
  rwa [sub_add_cancel] at ht

/-- Use holomorphic graph projections, not the Hermitian projections `Flag.P`. -/
theorem projections (h : Horizontal (fun y ↦ (F y).fil) x) (p : ℤ) :
    ∃ R : E → V →L[ℂ] V, AnalyticAt ℂ R x ∧ ∀ᶠ y in 𝓝 x,
      LinearMap.IsProj ((grading (F y)).step p) (R y) := by
  refine ⟨fun y ↦ (F x).graph (F y) p, h.analyticAt_graph (F x).mem_hood p, ?_⟩
  filter_upwards [h.continuousAt.eventually (F x).hood_mem_nhds] with y hy
  rw [grading_step]
  exact ⟨(F x).graph_mem (F y) p, fun _ hv ↦ Flag.graph_eq hy hv⟩

omit [NormedSpace ℂ E] in
/-- A projection germ already forces local constancy of the rank of its range. -/
theorem rank_germ {A : E → Submodule ℂ V} {P : E → V →L[ℂ] V} (hc : ContinuousAt P x)
    (hp : ∀ᶠ y in 𝓝 x, LinearMap.IsProj (A y) (P y)) :
    ∀ᶠ y in 𝓝 x, finrank ℂ (A y) = finrank ℂ (A x) := by
  let tr : (V →L[ℂ] V) →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ V).comp LinearMap.toContinuousLinearMap.symm.toLinearMap
  let S := Set.range (fun i : Fin (finrank ℂ V + 1) ↦ (i.val : ℂ))
  have hclosed : IsClosed (S \ {tr (P x)}) := (Set.finite_range _).sdiff.isClosed
  have ht : ContinuousAt (fun y ↦ tr (P y)) x :=
    tr.continuous_of_finiteDimensional.continuousAt.comp hc
  filter_upwards [hp, ht.eventually (hclosed.isOpen_compl.mem_nhds (by simp))] with y hy h
  have htrace (z : E) (hz : LinearMap.IsProj (A z) (P z)) :
      tr (P z) = (finrank ℂ (A z) : ℂ) := by
    change LinearMap.trace ℂ V (P z).toLinearMap = _
    have hz' : LinearMap.IsProj (A z) (P z).toLinearMap := ⟨hz.map_mem, hz.map_id⟩
    exact hz'.trace
  have he : tr (P y) = tr (P x) := by
    by_contra hn
    exact h ⟨⟨⟨_, Nat.lt_succ_of_le (A y).finrank_le⟩, (htrace y hy).symm⟩, hn⟩
  exact Nat.cast_injective (R := ℂ) ((htrace y hy).symm.trans (he.trans (htrace x hp.self_of_nhds)))

omit [FiniteDimensional ℂ V] in
theorem mem_invisible {f : E → Fil V} {u : E} : u ∈ invisible f x ↔ DropsAt f x u 0 := by
  constructor
  · intro h p s ha hm
    rw [sub_zero]
    exact h p s ⟨ha, hm⟩
  · intro h p s hs
    simpa only [sub_zero] using h p s hs.hol hs.mem

end Horizontal

section Transfer

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
  {H : Set (V →ₗ[ℂ] V)} (e : C ≃ₗ[ℂ] commutant H) {F : E → Flag M} {x : E}

/-- Endomorphisms in the centralizer carrying each `f p` into `f (p+r)`. -/
def centralFil (f : Fil V) : Fil C := fun r ↦
  (endStep f r).comap ((commutant H).subtype.comp e.toLinearMap)

variable (hH : ∀ y, ∀ g ∈ H, ∀ p v, v ∈ (grading (F y)).piece p → g v ∈ (grading (F y)).piece p)

omit [NormedSpace ℂ E] [NormedAddCommGroup E] [FiniteDimensional ℂ C] in
theorem central_step (y : E) (r : ℤ) :
    (((grading (F y)).centralGrading (H := H) (hH y)).step r).comap e.toLinearMap =
      centralFil e (F y).fil r := by
  rw [centralGrading_step, grading_step, ← Submodule.comap_comp]
  rfl

include hH

/-- The centralizer inherits analytic projection germs from the upstream `Horizontal` test. -/
theorem central_projections (h : Horizontal (fun y ↦ (F y).fil) x) (r : ℤ) :
    ∃ P : E → C →L[ℂ] C, AnalyticAt ℂ P x ∧ ∀ᶠ y in 𝓝 x,
      LinearMap.IsProj (centralFil e (F y).fil r) (P y) := by
  have t := analytic_centralGrading_projections (fun y ↦ grading (F y)) hH e (projections h) r
  simpa only [central_step e hH] using t

theorem central_rank (h : Horizontal (fun y ↦ (F y).fil) x) (r : ℤ) :
    ∀ᶠ y in 𝓝 x, finrank ℂ (centralFil e (F y).fil r) = finrank ℂ (centralFil e (F x).fil r) := by
  obtain ⟨P,ha,hp⟩ := central_projections e hH h r
  exact rank_germ ha.continuousAt hp

/-- Kernel equality in the upstream definition, with all derivatives taken on actual
sections. There is no assumed Higgs field or comparison of two differentials. -/
theorem central_invisible (h : Horizontal (fun y ↦ (F y).fil) x) :
    invisible (fun y ↦ centralFil e (F y).fil) x = invisible (fun y ↦ (F y).fil) x := by
  ext u
  rw [mem_invisible, mem_invisible]
  have t := dropsAt_centralGrading_iff (fun y ↦ grading (F y)) hH e (projections h) u
    (k := 0) le_rfl
  simpa only [central_step e hH, grading_step] using t

/-- Griffiths transversality and holomorphy on the centralizer in `VHS.Horizontal`. -/
theorem central_horizontal (h : Horizontal (fun y ↦ (F y).fil) x) :
    Horizontal (fun y ↦ centralFil e (F y).fil) x where
  rank r := (central_rank e hH h r).mono fun _ he ↦ he.le
  lift r v hv := by
    obtain ⟨s, ha, hm, hs⟩ := hasSectionsAt_of_projections (F := fun y ↦ centralFil e (F y).fil)
      (central_projections e hH h) r v hv
    refine ⟨s, ⟨ha, hm⟩, hs, fun u ↦ ?_⟩
    have ht : DropsAt (fun y ↦ centralFil e (F y).fil) x u 1 := by
      have t := dropsAt_centralGrading_iff (fun y ↦ grading (F y)) hH e (projections h) u
        (k := 1) (by decide)
      simp only [central_step e hH, grading_step] at t
      exact t.mpr (all_sections h u)
    exact ht r s ha hm

/-- Local constancy for individual Hodge summands, as opposed to filtration steps.
The positive model gives a uniform finite set of indices. Work over its invariant
flags so that only continuity at the single point `x` is needed on the base. -/
theorem central_grade_rank (h : Horizontal (fun y ↦ (F y).fil) x) (d : ℤ) :
    ∀ᶠ y in 𝓝 x, finrank ℂ ((grading (F y)).centralPiece H d) =
      finrank ℂ ((grading (F x)).centralPiece H d) := by
  let S := {B : Flag M // ∀ g ∈ H, ∀ p v, v ∈ (grading B).piece p → g v ∈ (grading B).piece p}
  let A : E → S := fun y ↦ ⟨F y, hH y⟩
  have hs (B : S) (v : V) : ∑ i ∈ M.steps, (grading B.val).proj i v = v := by
    simp only [grading_proj, ContinuousLinearMap.coe_coe, Flag.sum_Q]
  have hc (i : ℤ) (v : V) : Continuous fun B : S ↦ (grading B.val).proj i v := by
    simp only [grading_proj, ContinuousLinearMap.coe_coe, Flag.Q]
    exact (((Flag.continuous_P i).sub (Flag.continuous_P (i+1))).comp
      continuous_subtype_val).clm_apply continuous_const
  obtain ⟨O, ho, hx, hr⟩ := central_rank_neighbourhood (fun B : S ↦ grading B.val)
    (H := H) (fun B ↦ B.property) M.steps hs hc d (A x)
  have ha : ContinuousAt A x := IsInducing.subtypeVal.continuousAt_iff.mpr h.continuousAt
  exact (ha.eventually (ho.mem_nhds hx)).mono fun y hy ↦ hr (A y) hy

end Transfer

section LocalLift

variable {f : E → Fil V} {U : Set E} {x : E} {H : Set (V →ₗ[ℂ] V)}

/-- The marking changes in `Model.orbit` fixing the given lift throughout `U`,
viewed in the endomorphism space in which we take the centralizer. -/
def fixing (M : Model V) (f : E → Fil V) (U : Set E) : Set (V →ₗ[ℂ] V) :=
  {T | ∃ g : V ≃ₗ[ℂ] V, g.toLinearMap = T ∧ (∀ v w, M.h (g v) (g w) = M.h v w) ∧
    (∀ v, g v ∈ M.Λ ↔ v ∈ M.Λ) ∧ ∀ y ∈ U, ∀ i v, g v ∈ f y i ↔ v ∈ f y i}

omit [NormedSpace ℂ E] in
/-- A germ suffices. Fill the complement of its positive domain by the flag at `x`.
This preserves all the given stabilizers without requiring global positivity. -/
theorem fixed_flags (hp : ∀ᶠ y in 𝓝 x, M.Positive (f y)) (hu : U ∈ 𝓝 x)
    (hs : H ⊆ fixing M f U) :
    ∃ F : E → Flag M, f =ᶠ[𝓝 x] (fun y ↦ (F y).fil) ∧
      ∀ y, ∀ g ∈ H, ∀ p v, v ∈ (grading (F y)).piece p → g v ∈ (grading (F y)).piece p := by
  classical
  let F : E → Flag M := fun y ↦ if h : y ∈ U ∧ M.Positive (f y) then ⟨f y, h.2⟩
    else ⟨f x, hp.self_of_nhds⟩
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [hu, hp] with y hy hy'
    simp only [F, dite_eq_left (And.intro hy hy')]
  · intro y T hT
    obtain ⟨g, rfl, hg, _, hf⟩ := hs hT
    apply preserves_grade (F y) g hg
    unfold F
    split
    · next h => exact hf y h.1
    · exact hf x (mem_of_mem_nhds hu)

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]

/-- On a positive germ, passage to the centralizer of any set of marking changes
fixing the lift preserves horizontality and the full infinitesimal kernel.
The filtration steps have locally constant rank and analytic projectors. -/
theorem transfer_at (e : C ≃ₗ[ℂ] commutant H) (hs : H ⊆ fixing M f U)
    (hu : U ∈ 𝓝 x) (hp : ∀ᶠ y in 𝓝 x, M.Positive (f y)) (hh : Horizontal f x) :
    let c := fun y ↦ centralFil e (f y)
    Horizontal c x ∧ invisible c x = invisible f x ∧
    ∀ r, (∀ᶠ y in 𝓝 x, finrank ℂ (c y r) = finrank ℂ (c x r)) ∧
      ∃ P : E → C →L[ℂ] C, AnalyticAt ℂ P x ∧ ∀ᶠ y in 𝓝 x, LinearMap.IsProj (c y r) (P y) := by
  obtain ⟨F, he, hH⟩ := fixed_flags hp hu hs
  have h := hh.congr he
  have hc : (fun y ↦ centralFil e (F y).fil) =ᶠ[𝓝 x] (fun y ↦ centralFil e (f y)) :=
    he.symm.fun_comp (centralFil e)
  refine ⟨(central_horizontal e hH h).congr hc, ?_, fun r ↦ ?_⟩
  · exact (invisible_congr hc).symm.trans ((central_invisible e hH h).trans
      (invisible_congr he).symm)
  · obtain ⟨P, ha, hm⟩ := central_projections e hH h r
    have hr : ∀ᶠ y in 𝓝 x, LinearMap.IsProj (centralFil e (f y) r) (P y) := by
      filter_upwards [hm, he] with y hy ey
      rw [ey]
      exact hy
    exact ⟨rank_germ ha.continuousAt hr, P, ha, hr⟩

variable [FiniteDimensional ℂ E] {obs : E → Set (Fil V)} {a : E}

/-- The local immersion step of §4.2 with exactly the lift and discrete-observation
hypotheses of `Positive.lifts_immersion`. The centralizer is constructed on the
chosen neighbourhood, without a separate variation or immersion hypothesis on it. -/
theorem lifts_central_immersion (h : M.Lifts obs f a) (hu : U ∈ 𝓝 a)
    (hi : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, obs y = obs x → y = x) :
    let c := fun y ↦ centralFil (C := ↥(normedCommutant (fixing M f U)))
      (H := fixing M f U) (toCommutant (fixing M f U)) (f y)
    (∀ᶠ x in 𝓝 a, Horizontal c x ∧ invisible c x = invisible f x) ∧
      ∃ᶠ x in 𝓝 a, Horizontal c x ∧ invisible c x = ⊥ := by
  let D := normedCommutant (fixing M f U)
  let e : ↥D ≃ₗ[ℂ] commutant (fixing M f U) := toCommutant (fixing M f U)
  have ht : ∀ᶠ x in 𝓝 a, Horizontal (fun y ↦ centralFil (C := ↥D) e (f y)) x ∧
      invisible (fun y ↦ centralFil (C := ↥D) e (f y)) x = invisible f x := by
    have hp : ∀ᶠ y in 𝓝 a, M.Positive (f y) := h.mono fun _ hy ↦ hy.1
    filter_upwards [h, hp.eventually_nhds, eventually_eventually_nhds.mpr hu] with x hx hx' hu'
    have hs := transfer_at (C := ↥D) e (Set.Subset.refl _) hu' hx' hx.2.1
    exact ⟨hs.1, hs.2.1⟩
  refine ⟨ht, ?_⟩
  exact ((Positive.lifts_immersion h hi).and_eventually ht).mono fun _ hy ↦
    ⟨hy.2.1, hy.2.2.trans hy.1⟩

end LocalLift

end Positive.HodgeAdapter
end
