import DengSchwarzNear

/-! # Analytic coefficients of an actual graded horizontal differential

The Hodge projection is not assumed holomorphic. Instead, use the holomorphic
complementary graph projection modulo the upper filtration step. In that
quotient the projected horizontal derivative has analytic coordinates in
any independent family of projected analytic lifts that contains it in its
span. The rectangular case and zero-dimensional target are included.
-/
noncomputable section
open Filter Topology Metric Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng
open PathGeneration HodgeAdapter Q478.Twelve.CentralPolarization
  Q478.Twelve.PolarizedDifferential Q478.Twelve.PolarizedCurvature PolyDisc Higgs.Plucker
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {r : ℕ}

private theorem det_analytic {R : E → Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun y => R y i j) x) :
    AnalyticAt ℂ (fun y => (R y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact AnalyticAt.fun_mul analyticAt_const (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

/-- Recover the analytic coefficients from an arbitrary expansion in an
independent moving family. Only independence at the centre is needed. -/
theorem analytic_of_expansion {v : Fin r → E → V} {f : E → V} {c : E → Cn r}
    (hv : ∀ i, AnalyticAt ℂ (v i) x) (hf : AnalyticAt ℂ f x)
    (hi : LinearIndependent ℂ (fun i => v i x))
    (he : ∀ᶠ y in 𝓝 x, f y = ∑ i, c y i • v i y) : AnalyticAt ℂ c x := by
  obtain ⟨g,hg⟩ := (Fintype.linearCombination ℂ (fun i => v i x)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)
  let R (y : E) := Matrix.of fun i j => g (v j y) i
  have hm (i j) : AnalyticAt ℂ (fun y => R y i j) x :=
    ((ContinuousLinearMap.proj i : Cn r →L[ℂ] ℂ).analyticAt _).comp
      ((g.toContinuousLinearMap.analyticAt _).comp (hv j))
  have hu (y : E) (a : Cn r) : (R y).mulVec a = g (∑ i, a i • v i y) := by
    ext j
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,
      dotProduct,R,Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hr : (R x).det ≠ 0 := by
    apply IsUnit.ne_zero
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    have hl : (R x).mulVec = id := by
      funext a
      rw [hu,← Fintype.linearCombination_apply]
      exact DFunLike.congr_fun hg a
    rw [hl]; exact Function.injective_id
  have hd := det_analytic (R := R) hm
  let b := fun y => g (f y)
  have hb : AnalyticAt ℂ b x := (g.toContinuousLinearMap.analyticAt _).comp hf
  have hc : AnalyticAt ℂ (fun y => (R y).det⁻¹ • (R y).cramer (b y)) x := by
    apply (hd.inv hr).fun_smul
    apply analyticAt_pi_iff.mpr
    intro i
    simp only [Matrix.cramer_apply]
    apply det_analytic (R := fun y => (R y).updateCol i (b y))
    intro j k
    by_cases hki : k = i
    · simp only [Matrix.updateCol_apply,ite_eq_left hki]
      exact analyticAt_pi_iff.mp hb j
    · simp only [Matrix.updateCol_apply,ite_eq_right hki]; exact hm j k
  apply hc.congr
  filter_upwards [hd.continuousAt.eventually_ne hr,he] with y hy heq
  have inj : Function.Injective (R y).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((R y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hy))
  apply inj
  rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,inv_smul_smul₀ hy,hu,← heq]

variable {M : Model V} {F : E → Flag M} {p : ℤ}

/-- The complement to the graph of the upper step is a holomorphic
representative of the quotient. The orthogonal splitting is used only
at the centre and to identify two classes fibrewise. -/
def residue (B G : Flag M) (p : ℤ) : V →L[ℂ] V :=
  ContinuousLinearMap.id ℂ V - B.graph G p

theorem residue_Q {B G : Flag M} (h : G ∈ B.hood) {v : V} (hv : v ∈ G.fil (p-1)) :
    residue B G p (G.Q (p-1) v) = residue B G p v := by
  rw [Flag.Q,sub_apply,G.P_eq hv,sub_add_cancel,map_sub]
  have he : residue B G p (G.P p v) = 0 := by
    rw [residue,sub_apply,ContinuousLinearMap.id_apply,
      Flag.graph_eq h (G.P_mem _ _), sub_self]
  rw [he, sub_zero]

theorem residue_center (B : Flag M) {v : V} (hv : v ∈ B.fil (p-1)) :
    residue B B p v = B.Q (p-1) v := by
  rw [residue,Flag.graph_self,Flag.Q,sub_apply,sub_apply,
    ContinuousLinearMap.id_apply,B.P_eq hv,sub_add_cancel]

theorem analytic_residue (h : Horizontal (fun y => (F y).fil) x) (p : ℤ)
    {g : E → V} (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => residue (F x) (F y) p (g y)) x := by
  have ha : AnalyticAt ℂ (fun y => residue (F x) (F y) p) x :=
    analyticAt_const.sub (h.analyticAt_graph (F x).mem_hood p)
  exact ((ContinuousLinearMap.id ℂ (V →L[ℂ] V)).analyticAt_bilinear _).comp (ha.prod hg)

/-- Holomorphy of the matrix entries follows from analytic filtration
lifts and the graded differential formula. No analyticity of the moving
orthogonal decompositions or coefficient functions is assumed. -/
theorem analytic_lowering_coeff {s : E → V} {v : Fin r → E → V} {w : E → E} {c : E → Cn r}
    (h : ∀ᶠ y in 𝓝 x, Horizontal (fun z => (F z).fil) y)
    (hs : IsSection (fun y => (F y).fil) x p s)
    (hv : ∀ i, IsSection (fun y => (F y).fil) x (p-1) (v i))
    (hi : LinearIndependent ℂ (fun i => (F x).Q (p-1) (v i x)))
    (hw : AnalyticAt ℂ w x)
    (he : ∀ᶠ y in 𝓝 x, lowering F y (w y) ((F y).Q p (s y)) =
      ∑ i, c y i • (F y).Q (p-1) (v i y)) : AnalyticAt ℂ c x := by
  have hx := h.self_of_nhds
  have ha : AnalyticAt ℂ (fun y => fderiv ℂ s y (w y)) x :=
    ((ContinuousLinearMap.id ℂ (E →L[ℂ] V)).analyticAt_bilinear _).comp (hs.hol.fderiv.prod hw)
  refine analytic_of_expansion (v := fun i y => residue (F x) (F y) p (v i y))
    (fun i => analytic_residue hx p (hv i).hol) (analytic_residue hx p ha) ?_ ?_
  · have hid (i) := residue_center (p := p) (F x) (hv i).mem.self_of_nhds
    simp_rw [hid]; exact hi
  · filter_upwards [h,he,hs.hol.eventually_analyticAt,hs.mem.eventually_nhds,
      eventually_all.mpr (fun i => (hv i).mem),hx.continuousAt.eventually (F x).hood_mem_nhds]
      with y hy heq hsy hsm hvy hood
    have hd : fderiv ℂ s y (w y) ∈ (F y).fil (p-1) := all_sections hy (w y) p s hsy hsm
    rw [lowering_section hy (s := s) ⟨hsy,hsm⟩] at heq
    have eq := congrArg (residue (F x) (F y) p) heq
    rw [residue_Q hood hd,map_sum] at eq
    simp only [map_smul,fun i => residue_Q hood (p := p) (hvy i)] at eq
    exact eq

#print axioms analytic_of_expansion
#print axioms residue_Q
#print axioms analytic_lowering_coeff
end Positive.Active.Deng
end
