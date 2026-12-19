import PositiveFlagPlots
import PolarizedFrames

/-!
# Polarization isometries on the flag domain (Definition 1.2 and §4.1)

Work with the Hermitian form of the period model. No invariance of the auxiliary
marking or of the ambient norm is needed. In particular, the proof works in
arbitrary target graph charts, even if their pullbacks are not graph hoods.
-/
noncomputable section
open Filter Set Topology
open scoped TensorProduct ComplexConjugate
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Twelve.PolarizedFrames

namespace Positive.PathGeneration
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V}

/-- Analytic scalar functions of all the graph coordinates are holomorphic
for the initial plot structure on flags. -/
theorem holAt_flag_chart_comp {B F : Flag M} (h : F ∈ B.hood)
    {f : (M.steps → Op V) → ℂ} (ha : AnalyticAt ℂ f (B.chart F)) :
    HolAt (f ∘ B.chart) F := by
  let e := (Module.finBasis ℂ (M.steps → Op V)).equivFun.toContinuousLinearEquiv
  have he : HolAt (fun y ↦ e (B.chart y)) F := by
    apply regAt_pi.mpr
    intro i
    let l : StrongDual ℂ (M.steps → Op V) :=
      (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    exact flag_probe_hol (B, l) h
  have hf := holAt_of_analyticAt (ha.comp_of_eq
    (e.symm.toContinuousLinearMap.analyticAt (e (B.chart F))) (e.symm_apply_apply _))
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using hf.comp (f := fun y ↦ e (B.chart y)) he

private theorem graph_of_range {C F : Flag M} (h : F ∈ C.hood) (i : ℤ) (T : Op V)
    (ht : ∀ v, T v ∈ F.fil i) (hu : IsUnit (1 - C.P i + T)) :
    T * Ring.inverse (1 - C.P i + T) = C.graph F i := by
  ext v
  refine Flag.injOn_P (Flag.hood_close h i) (ht _) (C.graph_mem ..) ?_
  rw [Flag.P_graph h]
  let x := Ring.inverse (1 - C.P i + T) v
  have hx : (1 - C.P i + T) x = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) v
  calc
    _ = C.P i (T x) := rfl
    _ = C.P i ((1 - C.P i + T) x) := by simp
    _ = _ := by rw [hx]

/-- A complex linear polarization isometry carrying the filtration step by
step induces a holomorphic flag map. The continuity follows from conjugating
the Hermitian projections. Holomorphy uses graph coordinates instead. -/
theorem holAt_flag_of_isometry (e : V ≃ₗ[ℂ] V) (iso : ∀ u v, M.h (e u) (e v) = M.h u v)
    {f : Flag M → Flag M} (fil : ∀ F i v, e v ∈ (f F).fil i ↔ v ∈ F.fil i)
    (z : Flag M) : HolAt f z := by
  let A : Op V := e.toContinuousLinearEquiv.toContinuousLinearMap
  let D : Op V := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have pr (F : Flag M) (i : ℤ) : (f F).P i = A * F.P i * D := by
    ext v
    obtain ⟨u, rfl⟩ := e.surjective v
    change (f F).P i (e u) = e (F.P i (e.symm (e u)))
    rw [e.symm_apply_apply]
    refine (f F).eq_of_h ((f F).P_mem _ _) ((fil F i _).mpr (F.P_mem ..)) ?_
    intro w hw
    rw [(f F).h_P _ hw]
    obtain ⟨a, rfl⟩ := e.surjective w
    rw [iso, iso, F.h_P _ ((fil F i a).mp hw)]
  have hc : Continuous f := by
    apply Flag.embedding_P.isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro i
    simp only [Function.comp_apply, pr]
    exact (continuous_const.mul (Flag.continuous_P i)).mul continuous_const
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  apply regAt_initial (T := fun _ : FlagProbe M ↦ ℂ) (k := .hol) flagProbe flagDomain
  refine Eventually.of_forall fun B ↦ ⟨hc.continuousAt, ?_⟩
  rintro ⟨C, l⟩ (h : f B ∈ C.hood)
  let T (i : M.steps) (X : M.steps → Op V) := A * X i * D
  let R (i : M.steps) (X : M.steps → Op V) := 1 - C.P i + T i X
  let Q (X : M.steps → Op V) (i : M.steps) := T i X * Ring.inverse (R i X)
  have atT (i) : AnalyticAt ℂ (T i) (B.chart B) := by
    exact (analyticAt_const.mul ((ContinuousLinearMap.proj i :
      (M.steps → Op V) →L[ℂ] Op V).analyticAt _)).mul analyticAt_const
  have atR (i) : AnalyticAt ℂ (R i) (B.chart B) := analyticAt_const.add (atT i)
  have unit (i) : IsUnit (R i (B.chart B)) := by
    unfold R T Flag.chart
    rw [Flag.graph_self, ← pr]
    exact Flag.hood_unit h _
  have atQ : AnalyticAt ℂ Q (B.chart B) := by
    apply analyticAt_pi_iff.mpr
    intro i
    have hi : AnalyticAt ℂ Ring.inverse (R i (B.chart B)) := analyticAt_inverse (unit i).unit
    exact (atT i).mul (hi.comp (f := R i) (atR i))
  apply (holAt_flag_chart_comp B.mem_hood ((l.analyticAt _).comp atQ)).congr
  have ev : ∀ᶠ F in 𝓝 B, ∀ i, IsUnit (R i (B.chart F)) := by
    apply eventually_all.mpr
    intro i
    have hb := B.continuousOn_chart.continuousAt B.hood_mem_nhds
    exact ((atR i).continuousAt.comp hb) (Units.isOpen.mem_nhds (unit i))
  filter_upwards [ev, hc.continuousAt.eventually (C.open_hood.mem_nhds h)] with F hu hf
  change l (Q (B.chart F)) = l (C.chart (f F))
  apply congrArg l
  funext i
  exact graph_of_range hf i (T i (B.chart F))
    (fun v ↦ (fil F i _).mpr (B.graph_mem F i (D v))) (hu i)

variable {G : Type} [Group G]

/-- Drop-in `hol` argument for the relative atlas when the action is already
specified by its effect on the filtration. -/
theorem holAt_flag_smul_of_isometry [MulAction G (Flag M)] (r : G → V ≃ₗ[ℂ] V)
    (iso : ∀ (k : G) u v, M.h (r k u) (r k v) = M.h u v)
    (fil : ∀ (k : G) (F : Flag M) i v, r k v ∈ (k • F).fil i ↔ v ∈ F.fil i)
    (k : G) (z : Flag M) : HolAt (fun y : Flag M ↦ k • y) z :=
  holAt_flag_of_isometry (r k) (iso k) (fil k) z

namespace FlagIsometry

section Linear

omit [FiniteDimensional ℂ V] in
/-- Transport by a polarization isometry, with no marking constraint. -/
def push (e : V ≃ₗ[ℂ] V) (iso : ∀ u v, M.h (e u) (e v) = M.h u v)
    (F : Flag M) : Flag M where
  fil i := (F.fil i).map e.toLinearMap
  pos := by
    constructor
    · exact fun _ _ h ↦ Submodule.map_mono (F.pos.anti h)
    · simp [F.pos.top]
    · simp [F.pos.bot]
    · rintro i _ ⟨v, hv, rfl⟩ hn h
      change 0 < _ * (M.h (e v) (e v)).re
      rw [iso]
      refine F.pos.pos i v hv (by rintro rfl; exact hn (map_zero _)) fun w hw ↦ ?_
      rw [← iso]
      exact h _ ⟨w, hw, rfl⟩

omit [FiniteDimensional ℂ V] in
theorem mem_push (e : V ≃ₗ[ℂ] V) (iso : ∀ u v, M.h (e u) (e v) = M.h u v)
    (F : Flag M) (i : ℤ) (v : V) : e v ∈ (push e iso F).fil i ↔ v ∈ F.fil i := by
  change e v ∈ (F.fil i).map e.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

variable (r : G →* (V ≃ₗ[ℂ] V)) (iso : ∀ (k : G) u v, M.h (r k u) (r k v) = M.h u v)

/-- The unmarked action. Install it locally to avoid changing any previously
specified action of the same group. -/
@[instance_reducible] def action : MulAction G (Flag M) where
  smul k := push (r k) (iso k)
  one_smul F := by
    apply OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Flag.ext
    funext i
    change (F.fil i).map (r 1).toLinearMap = _
    rw [map_one]
    exact Submodule.map_id _
  mul_smul k l F := by
    apply OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Flag.ext
    funext i
    change (F.fil i).map (r (k * l)).toLinearMap =
      ((F.fil i).map (r l).toLinearMap).map (r k).toLinearMap
    rw [map_mul]
    exact Submodule.map_comp (r l).toLinearMap (r k).toLinearMap _

omit [FiniteDimensional ℂ V] in
theorem mem_action (k : G) (F : Flag M) (i : ℤ) (v : V) :
    letI := action r iso
    r k v ∈ (k • F).fil i ↔ v ∈ F.fil i :=
  mem_push (r k) (iso k) F i v

theorem holAt_action (k : G) (z : Flag M) :
    letI := action r iso
    HolAt (fun y : Flag M ↦ k • y) z := by
  let := action r iso
  exact holAt_flag_smul_of_isometry r iso (mem_action r iso) k z

end Linear

variable {W : Type} [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)

/-- The representation already acting on the real fibre of the atlas. -/
def realRep (G W : Type) [Group G] [AddCommGroup W] [Module ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W] : G →* (W ≃ₗ[ℝ] W) where
  toFun := actionReal W
  map_one' := by ext v; exact one_smul G v
  map_mul' g h := by ext v; exact mul_smul g h v

/-- Scalar extension, using exactly the operators of `PolarizedFrames`. -/
def complexRep (G : Type) [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W] :
    G →* (V ≃ₗ[ℂ] V) where
  toFun := rho b
  map_one' := by
    ext v
    change rho b (1 : G) v = v
    rw [← split b v, map_add, map_smul, rho_in, rho_in, one_smul, one_smul]
  map_mul' g h := by
    ext v
    change rho b (g * h) v = rho b g (rho b h v)
    rw [← split b v]
    simp only [map_add, map_smul, rho_in, mul_smul]

omit [FiniteDimensional ℂ V] in
theorem complexRep_real (g : G) (v : W) :
    complexRep b G g (realIn b v) = realIn b (realRep G W g v) := rho_in b g v

omit [FiniteDimensional ℂ V] in
theorem rho_sigma (g : G) (v : V) : sigma b (rho b g v) = rho b g (sigma b v) := by
  rw [← split b v]
  simp only [map_add, map_smul, sigma_smul, rho_in, sigma_in]

omit [FiniteDimensional ℂ V] in
/-- It suffices to check the form on the real fibre, including the case of
an alternating real polarization multiplied by an imaginary scalar. -/
theorem iso_of_real
    (hr : ∀ (g : G) u v, M.h (realIn b (g • u)) (realIn b (g • v)) =
      M.h (realIn b u) (realIn b v)) (g : G) (u v : V) :
    M.h (rho b g u) (rho b g v) = M.h u v := by
  rw [← split b u, ← split b v]
  simp only [map_add, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
    rho_in, hr]

omit [FiniteDimensional ℂ V] in
theorem iso_of_polarization (Q : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (c : ℂ)
    (form : ∀ u v, M.h (realIn b u) (realIn b v) = c * (Q u v : ℂ))
    (pres : ∀ (g : G) u v, Q (g • u) (g • v) = Q u v) (g : G) (u v : V) :
    M.h (rho b g u) (rho b g v) = M.h u v :=
  iso_of_real b (fun k x y ↦ by rw [form, form, pres]) g u v

section Real

variable (Q : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (c : ℂ)
    (form : ∀ u v, M.h (realIn b u) (realIn b v) = c * (Q u v : ℂ))
    (pres : ∀ (g : G) u v, Q (g • u) (g • v) = Q u v)

/-- Canonical action on positive flags attached to the real polarization.
The scalar `c` allows either parity of the weight. -/
@[instance_reducible] def realAction : MulAction G (Flag M) :=
  action (complexRep b G) (iso_of_polarization b Q c form pres)

omit [FiniteDimensional ℂ V] in
theorem mem_realAction (k : G) (F : Flag M) (i : ℤ) (v : V) :
    letI := realAction b Q c form pres
    rho b k v ∈ (k • F).fil i ↔ v ∈ F.fil i :=
  mem_action (complexRep b G) (iso_of_polarization b Q c form pres) k F i v

/-- With the induced action this discharges the `hol` argument outright. -/
theorem holAt_realAction (k : G) (z : Flag M) :
    letI := realAction b Q c form pres
    HolAt (fun y : Flag M ↦ k • y) z :=
  holAt_action (complexRep b G) (iso_of_polarization b Q c form pres) k z

include form pres in
/-- For a pre-existing action it suffices to identify the transported filtration. -/
theorem holAt_smul_of_polarization [MulAction G (Flag M)]
    (fil : ∀ (k : G) (F : Flag M) i v, rho b k v ∈ (k • F).fil i ↔ v ∈ F.fil i)
    (k : G) (z : Flag M) : HolAt (fun y : Flag M ↦ k • y) z :=
  holAt_flag_smul_of_isometry (rho b) (iso_of_polarization b Q c form pres) fil k z

end Real

omit [FiniteDimensional ℂ V] in
theorem realIn_injective : Function.Injective (realIn b) := by
  have h (w : W) : realPart b (realIn b w) = w := by simpa using (parts b w 0).1
  exact Function.LeftInverse.injective (f := realIn b) (g := realPart b) h

include b in
/-- The finite-dimensionality required by the atlas follows from its
complex model and the scalar extension identification. -/
theorem finiteDimensional_real : FiniteDimensional ℝ W := by
  let : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  exact FiniteDimensional.of_injective (realIn b) (realIn_injective b)

omit [FiniteDimensional ℂ V] in
theorem complexRep_injective [FaithfulSMul G W] : Function.Injective (complexRep b G) := by
  intro k l h
  apply eq_of_smul_eq_smul (α := W)
  intro w
  apply realIn_injective b
  rw [← rho_in b k, ← rho_in b l]
  exact DFunLike.congr_fun h (realIn b w)

section Subgroup

/-- All real linear isometries of the given bilinear form. -/
def realIsometries (Q : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Subgroup (W ≃ₗ[ℝ] W) where
  carrier := {g | ∀ u v, Q (g u) (g v) = Q u v}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' {g h} hg hh := fun u v ↦ (hg (h u) (h v)).trans (hh u v)
  inv_mem' {g} hg := by
    intro u v
    simpa using (hg (g.symm u) (g.symm v)).symm

variable (Q : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (c : ℂ)
    (form : ∀ u v, M.h (realIn b u) (realIn b v) = c * (Q u v : ℂ))
    (Γ : Subgroup (W ≃ₗ[ℝ] W)) (hΓ : Γ ≤ realIsometries Q)

/-- Restricting to a subgroup uses the actual defining real representation. -/
theorem realRep_subgroup : realRep Γ W = Γ.subtype := by
  ext k v
  rfl

include hΓ in
theorem subgroup_preserves (k : Γ) (u v : W) : Q (k • u) (k • v) = Q u v :=
  hΓ k.property u v

/-- No extra real representation or flag-action data are needed for the
(countable) subgroup occurring in Definition 1.2. -/
@[instance_reducible] def subgroupAction : MulAction Γ (Flag M) :=
  realAction b Q c form (subgroup_preserves Q Γ hΓ)

theorem holAt_subgroupAction :
    letI := subgroupAction b Q c form Γ hΓ
    ∀ (k : Γ) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z :=
  holAt_realAction b Q c form (subgroup_preserves Q Γ hΓ)

omit [FiniteDimensional ℂ V] in
/-- Orbit compatibility for this action can be tested directly on each
filtration step, without choosing isometries locally continuously. -/
theorem subgroup_orbit_iff (F F' : Flag M) :
    letI := subgroupAction b Q c form Γ hΓ
    (∃ k : Γ, k • F = F') ↔ ∃ k : Γ, ∀ i v, rho b k v ∈ F'.fil i ↔ v ∈ F.fil i := by
  let := subgroupAction b Q c form Γ hΓ
  have hm := mem_realAction b Q c form (subgroup_preserves Q Γ hΓ)
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, hm k F⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Flag.ext
    funext i
    apply Submodule.ext
    intro v
    obtain ⟨w, rfl⟩ := (rho b k).surjective v
    exact (hm k F i w).trans (hk i w).symm

end Subgroup

section Datum

variable {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Y : Type} [MulAction G Y] (D : Datum b G Y M)

/-- An existing real period datum gives an action on the ambient flag space,
even when the image of the period domain is a proper subset. -/
@[instance_reducible] def datumAction : MulAction G (Flag M) :=
  action (complexRep b G) D.iso

theorem holAt_datumAction (k : G) (z : Flag M) :
    letI := datumAction D
    HolAt (fun y : Flag M ↦ k • y) z := holAt_action (complexRep b G) D.iso k z

omit [FiniteDimensional ℂ V] in
theorem datumAction_flag (k : G) (y : Y) :
    letI := datumAction D
    k • D.flag y = D.flag (k • y) := by
  let := datumAction D
  apply OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Flag.ext
  funext i
  apply Submodule.ext
  intro v
  obtain ⟨w, rfl⟩ := (rho b k).surjective v
  exact (mem_action (complexRep b G) D.iso k (D.flag y) i w).trans (D.equiv k y i w).symm

end Datum
end FlagIsometry

end Positive.PathGeneration
#print axioms Positive.PathGeneration.holAt_flag_of_isometry
#print axioms Positive.PathGeneration.FlagIsometry.holAt_action
#print axioms Positive.PathGeneration.FlagIsometry.holAt_smul_of_polarization
#print axioms Positive.PathGeneration.FlagIsometry.holAt_realAction
#print axioms Positive.PathGeneration.FlagIsometry.holAt_subgroupAction
#print axioms Positive.PathGeneration.FlagIsometry.subgroup_orbit_iff
#print axioms Positive.PathGeneration.FlagIsometry.finiteDimensional_real
#print axioms Positive.PathGeneration.FlagIsometry.complexRep_injective
#print axioms Positive.PathGeneration.FlagIsometry.holAt_datumAction
#print axioms Positive.PathGeneration.FlagIsometry.datumAction_flag
end
