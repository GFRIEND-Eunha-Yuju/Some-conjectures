import PathLocalSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Simultaneous conjugacy of normal meridians

Use a homotopy of the entire torus, so that a single conjugator works for every
axis and for their bounded products. A change of local equation is multiplication
by a unit in the local ring. Contracting the argument of this unit, while keeping
the rotating factor nonzero, compares a normal family to a reference chart.
-/

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData
open Q478.Cover Q478.Cover.BoundaryInertia
open scoped unitInterval

namespace Positive.PathGeneration.LocalSystem
open TransverseOrders OrderComparison
noncomputable section
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X] {o : X} {n k d : ℕ} {R : ℝ}

/-- The trace of the torus base point supplies the same conjugator on every axis. -/
theorem basedAxes_homotopic {f g : C(Fin n → Circle, X)} (h : f.Homotopic g)
    (r : Path o (f 1)) (s : Path o (g 1)) :
    ∃ a : FundamentalGroup X o, ∀ i, a * basedAxes f r i = basedAxes g s i * a := by
  obtain ⟨H⟩ := h
  let u := Path.Homotopic.Quotient.mk r
  let v := Path.Homotopic.Quotient.mk s
  let w := Path.Homotopic.Quotient.mk (H.evalAt 1)
  refine ⟨FundamentalGroup.fromPath ((u.trans w).trans v.symm), fun i => ?_⟩
  have hp : (axis f i).toPath.trans w = w.trans (axis g i).toPath :=
    Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H (loopPath (axisLoop turn i)))
  change (u.trans ((axis f i).toPath.trans u.symm)).trans ((u.trans w).trans v.symm) =
    ((u.trans w).trans v.symm).trans (v.trans ((axis g i).toPath.trans v.symm))
  open Path.Homotopic.Quotient in
    simp only [trans_assoc]
  open Path.Homotopic.Quotient in
    rw [← trans_assoc u.symm u, symm_trans, refl_trans, ← trans_assoc v.symm v,
      symm_trans, refl_trans, ← trans_assoc (axis f i).toPath w, hp, trans_assoc]

/-- A path in a punctured disc. The phases are those of the endpoints only. -/
private theorem join_disc {z w : ℂ} (hz : z ∈ punctured R) (hw : w ∈ punctured R) :
    JoinedIn (punctured R) z w := by
  let p : Path z w := {
    toFun := fun t => (((1 - t.val) * ‖z‖ + t.val * ‖w‖ : ℝ) : ℂ) *
      (Circle.exp ((1 - t.val) * z.arg + t.val * w.arg) : ℂ)
    continuous_toFun := by fun_prop
    source' := by simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    target' := by simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] }
  refine ⟨p,fun t => ?_⟩
  have hr : (1 - t.val) * ‖z‖ + t.val * ‖w‖ ∈ Set.Ioo 0 R :=
    (convex_Ioo (0 : ℝ) R) ⟨norm_pos_iff.mpr hz.1,hz.2⟩ ⟨norm_pos_iff.mpr hw.1,hw.2⟩
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have he : ‖p t‖ = (1 - t.val) * ‖z‖ + t.val * ‖w‖ := by
    change ‖(((1 - t.val) * ‖z‖ + t.val * ‖w‖ : ℝ) : ℂ) *
      (Circle.exp ((1 - t.val) * z.arg + t.val * w.arg) : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  exact ⟨norm_pos_iff.mp (he.symm ▸ hr.1), he.symm ▸ hr.2⟩

/-- Moving the starting point or shrinking the radii preserves the full torus. -/
theorem normalTorus_homotopic {χ : ℂ × (Fin n → ℂ) → X} (hc : ContinuousOn χ (domain n R))
    {v w : ℂ × (Fin n → ℂ)} (hv : v ∈ domain n R) (hw : w ∈ domain n R) :
    (normalTorus hc hv).Homotopic (normalTorus hc hw) := by
  choose p hp using fun i => join_disc (hv.2 i) (hw.2 i)
  let f : I × (Fin n → Circle) → ℂ × (Fin n → ℂ) := fun q =>
    ((1 - q.1.val) • v.1 + q.1.val • w.1, fun i => p i q.1 * (q.2 i : ℂ))
  have hm (q : I × (Fin n → Circle)) : f q ∈ domain n R := by
    refine ⟨mem_ball_zero_iff.mp ?_, fun i => ?_⟩
    · exact convex_ball (0 : ℂ) R (mem_ball_zero_iff.mpr hv.1) (mem_ball_zero_iff.mpr hw.1)
        (sub_nonneg.mpr q.1.property.2) q.1.property.1 (sub_add_cancel _ _)
    · exact ⟨mul_ne_zero (hp i q.1).1 (q.2 i).coe_ne_zero, by simpa [f] using (hp i q.1).2⟩
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨⟨⟨χ ∘ f,hc.comp_continuous hf hm⟩,fun θ => ?_,fun θ => ?_⟩⟩
  · simp [normalTorus, f, torus]
  · simp [normalTorus, f, torus]

/-- Change both the path from the global base point and the point of the
punctured chart. This applies also to the abstract `Active.slice`. -/
theorem basedAxes_change_radius {χ : ℂ × (Fin n → ℂ) → X} (hc : ContinuousOn χ (domain n R))
    {v w : ℂ × (Fin n → ℂ)} (hv : v ∈ domain n R) (hw : w ∈ domain n R)
    (r : Path o (normalTorus hc hv 1)) (s : Path o (normalTorus hc hw 1)) :
    ∃ a : FundamentalGroup X o, ∀ i,
      a * basedAxes (normalTorus hc hv) r i = basedAxes (normalTorus hc hw) s i * a :=
  basedAxes_homotopic (normalTorus_homotopic hc hv hw) r s

/-- In a local ring equal principal ideals have generators differing by a unit.
No integrality assumption on the ambient scheme is needed. -/
private theorem unit_factor {A : Type} [CommRing A] [IsLocalRing A] {a b : A}
    (hab : Ideal.span {a} = Ideal.span {b}) : ∃ u : A, IsUnit u ∧ a = b * u := by
  have hba : b ∣ a := Ideal.mem_span_singleton.mp (hab ▸ (Ideal.subset_span (s := {a}) rfl))
  have hab' : a ∣ b := Ideal.mem_span_singleton.mp (hab.symm ▸ (Ideal.subset_span (s := {b}) rfl))
  obtain ⟨u,hu⟩ := hba
  obtain ⟨v,hv⟩ := hab'
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (u * v) with h|h
  · exact ⟨u, isUnit_of_mul_isUnit_left h, hu⟩
  have h0 : b * (1 - u * v) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← hu, ← hv, sub_self]
  have hb : b = 0 := h.mul_left_eq_zero.mp h0
  exact ⟨1, isUnit_one, by rw [hu, hb, zero_mul, zero_mul]⟩

variable {Y O Z : SchFT ℂ} {j : O ⟶ Y} {μ : Z ⟶ Y} {ι : Type} {D : ι → Y.X.IdealSheafData}

/-- Equality of the two stalk ideals gives the actual continuous unit near
`y`, with the evaluation identity on a neighbourhood of complex points. -/
theorem eval_change_of_generator (y : Y.ratPt) {w v : Y.X.Raw}
    (hw : Y.X.RegAt y.val.support w) (hv : Y.X.RegAt y.val.support v)
    (h : Ideal.span {w y.val.support} = Ideal.span {v y.val.support}) :
    ∃ u : Y.ratPt → ℂ, ∀ᶠ z in 𝓝 y, ContinuousAt u z ∧ u z ≠ 0 ∧
      z.val.eval w = z.val.eval v * u z := by
  obtain ⟨c,hc,he⟩ := unit_factor h
  obtain ⟨a,ha,hac⟩ := Y.X.exists_regAt c
  let u : Y.ratPt → ℂ := fun z => z.val.eval a
  have hne : u y ≠ 0 := (y.val.eval_ne_zero_iff a).mpr (hac.symm ▸ hc)
  have ht : Tendsto (fun z : Y.ratPt => z.val.support) (𝓝 y) (𝓝 y.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto y
  have hcont : ∀ᶠ z in 𝓝 y, ContinuousAt u z := by
    filter_upwards [ht.eventually ha.eventually] with z hz
    exact (hz.holAt_eval (x := z.val)).continuousAt.comp continuous_subtype_val.continuousAt
  have eq : w y.val.support = (v * a) y.val.support := by rw [Pi.mul_apply, hac, he]
  refine ⟨u,?_⟩
  filter_upwards [hcont, hcont.self_of_nhds.eventually_ne hne,
    ht.eventually (hw.eventuallyEq (hv.mul ha) eq)] with z hz hn hez
  have he' : z.val.eval w = z.val.eval (v * a) := congrArg z.val.evalOs hez
  exact ⟨hz, hn, he'.trans (map_mul _ _ _)⟩

/-- The germ on the central normal disc only. This retains exactly the
geometric information used below, including the order of the branches. -/
structure NormalGerm (j : O ⟶ Y) (D : ι → Y.X.IdealSheafData) (y : Y.ratPt)
    (l : Fin n → ι) (χ : ℂ × (Fin n → ℂ) → O.ratPt) where
  w : Fin n → Y.X.Raw
  regular : ∀ i, Y.X.RegAt y.val.support (w i)
  eqn : ∀ i, (D (l i)).stalk y.val.support = Ideal.span {w i y.val.support}
  g : (Fin n → ℂ) → Y.ratPt
  zero : g 0 = y
  cont : ∀ᶠ p in 𝓝 (0 : Fin n → ℂ), ContinuousAt g p
  normal : ∀ᶠ p in 𝓝 (0 : Fin n → ℂ), ∀ i, (g p).val.eval (w i) = p i
  lift : ∀ᶠ p in 𝓝 (0 : Fin n → ℂ), (∀ i, p i ≠ 0) → j.pt (χ (0,p)) = g p

local notation "AChart" => OAI.NumberTheory.Transcendence.Analytic.Chart
variable {y : Y.ratPt} {l : Fin n → ι} {χ χ' : ℂ × (Fin n → ℂ) → O.ratPt}
    {S : ℝ} {v v' : ℂ × (Fin n → ℂ)}

/-- A chart inverse on the central disc automatically supplies the germ,
even when the tangential coordinates of the slice vary away from zero. -/
theorem normalGerm_of_inverse (w : Fin n → Y.X.Raw)
    (e : AChart Y.ratPt ((Fin n → ℂ) × Cn d)) (hx : y ∈ e.source) (hz : (e y).1 = 0)
    (hw : ∀ i, Y.X.RegAt y.val.support (w i) ∧
        (D (l i)).stalk y.val.support = Ideal.span {w i y.val.support})
    (heq : ∀ z i, (e z).1 i = z.val.eval (w i)) (hR : 0 < R)
    (hinv : ∀ p, (0,p) ∈ domain n R → j.pt (χ (0,p)) = e.symm (p,(e y).2)) :
    Nonempty (NormalGerm j D y l χ) := by
  let f := fun p : Fin n → ℂ => (p, (e y).2)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hf0 : f 0 = e y := Prod.ext hz.symm rfl
  have ht := (hf.tendsto 0).eventually (e.open_target.eventually_mem (hf0.symm ▸ e.map_source hx))
  refine ⟨⟨w, fun i => (hw i).1, fun i => (hw i).2, e.symm ∘ f, ?_, ?_, ?_, ?_⟩⟩
  · rw [Function.comp_apply, hf0, e.left_inv hx]
  · exact ht.mono fun p hp => (e.symm_regAt hp).continuousAt.comp hf.continuousAt
  · filter_upwards [ht] with p hp i
    rw [← heq, Function.comp_apply, e.right_inv hp]
  · filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hR] with p hp hn
    exact hinv p ⟨by simpa using hR, fun i => ⟨hn i,
      (pi_norm_lt_iff (x := p) hR).mp (mem_ball_zero_iff.mp hp) i⟩⟩

/-- Keep the first variable rotating and contract the second one to zero.
Only germ identities are required. The interpolation can be undefined along
any of the coordinate planes in the first variable. -/
private theorem contract_units {f g : ℂ × (Fin n → ℂ) → X}
    (hf : ContinuousOn f (domain n R)) (hg : ContinuousOn g (domain n S))
    (hv : v ∈ domain n R) (hv' : v' ∈ domain n S)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → X) (u : Fin n → ℂ) (hu : ∀ i, u i ≠ 0)
    (hc : ∀ᶠ a in 𝓝 (0 : (Fin n → ℂ) × (Fin n → ℂ)),
      (∀ i, a.1 i ≠ 0) → ContinuousAt W a)
    (hdiag : ∀ᶠ p in 𝓝 (0 : Fin n → ℂ), (∀ i, p i ≠ 0) → W (p,p) = f (0,p))
    (hzero : ∀ᶠ p in 𝓝 (0 : Fin n → ℂ), (∀ i, p i ≠ 0) → W (p,0) = g (0,p * u)) :
    (normalTorus hf hv).Homotopic (normalTorus hg hv') := by
  have hR := lt_of_le_of_lt (norm_nonneg _) hv.1
  have hS := lt_of_le_of_lt (norm_nonneg _) hv'.1
  have hsmall : ∀ᶠ p in 𝓝 (0 : Fin n → ℂ), ‖p * u‖ < S :=
    ((continuous_id.mul continuous_const : Continuous (fun p : Fin n → ℂ => p * u)).norm.tendsto
      0).eventually (gt_mem_nhds (by simpa using hS))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hc
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hdiag.and (hzero.and hsmall))
  obtain ⟨s,hs,h⟩ := exists_between (lt_min (lt_min hδ hε) hR)
  let b : Fin n → ℂ := fun _ => s
  let p : (Fin n → Circle) → Fin n → ℂ := fun θ i => b i * (θ i : ℂ)
  have hp (θ : Fin n → Circle) : ‖p θ‖ < min (min δ ε) R := by
    apply (pi_norm_lt_iff (x := p θ) (hs.trans h)).mpr
    intro i
    change ‖(s : ℂ) * (θ i : ℂ)‖ < _
    rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hn (θ : Fin n → Circle) (i : Fin n) : p θ i ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (θ i).coe_ne_zero
  have hb : p 1 = b := by ext i; simp [p]
  have hm (θ : Fin n → Circle) := he (mem_ball_zero_iff.mpr (lt_min_iff.mp
    (lt_min_iff.mp (hp θ)).1).2)
  have hbR : (0,b) ∈ domain n R := by
    rw [← hb]
    exact ⟨by simpa using hR, fun i => ⟨hn 1 i,
      (pi_norm_lt_iff (x := p 1) hR).mp (lt_min_iff.mp (hp 1)).2 i⟩⟩
  have hbS : (0,b * u) ∈ domain n S := by
    rw [← hb]
    exact ⟨by simpa using hS, fun i => ⟨mul_ne_zero (hn 1 i) (hu i),
      (pi_norm_lt_iff (x := p 1 * u) hS).mp (hm 1).2.2 i⟩⟩
  refine (normalTorus_homotopic hf hv hbR).trans (ContinuousMap.Homotopic.trans ?_
    (normalTorus_homotopic hg hbS hv'))
  let A : I × (Fin n → Circle) → (Fin n → ℂ) × (Fin n → ℂ) :=
    fun a => (p a.2, (1 - a.1.val) • p a.2)
  have hA : Continuous A := by unfold A p; fun_prop
  have hW : Continuous (W ∘ A) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have h1 : ‖p a.2‖ < δ := (lt_min_iff.mp (lt_min_iff.mp (hp a.2)).1).1
    have hmem : A a ∈ ball 0 δ := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      refine ⟨h1,lt_of_le_of_lt ?_ h1⟩
      change ‖(1 - a.1.val) • p a.2‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr a.1.property.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ a.1.property.1)
    exact (hsub hmem (hn a.2)).comp hA.continuousAt
  refine ⟨⟨⟨W ∘ A,hW⟩,fun θ => ?_,fun θ => ?_⟩⟩
  · change W (p θ, (1 - (0 : I).val) • p θ) = f (0,p θ)
    simpa using (hm θ).1 (hn θ)
  · change W (p θ, (1 - (1 : I).val) • p θ) = g (0,fun i => (b * u) i * (θ i : ℂ))
    have eq : (fun i => (b * u) i * (θ i : ℂ)) = p θ * u :=
      funext fun i => mul_right_comm (b i) (u i) (θ i : ℂ)
    rw [eq]
    simpa using (hm θ).2.1 (hn θ)

/-- Compare a slice to the central normal disc of an arbitrary second chart.
The regular local equations need only generate the same branch ideals. -/
theorem NormalGerm.to_reference (F : NormalGerm j D y l χ)
    (hc : ContinuousOn χ (domain n R)) (hv : v ∈ domain n R)
    (w : Fin n → Y.X.Raw) (e : AChart Y.ratPt ((Fin n → ℂ) × Cn d))
    (hx : y ∈ e.source) (hz : (e y).1 = 0)
    (hw : ∀ i, Y.X.RegAt y.val.support (w i) ∧
        (D (l i)).stalk y.val.support = Ideal.span {w i y.val.support})
    (heq : ∀ z i, (e z).1 i = z.val.eval (w i))
    (ψ : (Fin n → ℂ) × Cn d → O.ratPt) (hψ : ContinuousOn ψ (Arc.normalLocus e))
    (hback : ∀ a : O.ratPt, j.pt a ∈ e.source → ψ (e (j.pt a)) = a)
    (hg : ContinuousOn (fun q : ℂ × (Fin n → ℂ) => ψ (q.2, (e y).2)) (domain n S))
    (hv' : v' ∈ domain n S) : (normalTorus hc hv).Homotopic (normalTorus hg hv') := by
  choose U hU using fun i => eval_change_of_generator y (hw i).1 (F.regular i)
    ((hw i).2.symm.trans (F.eqn i))
  have ht : Tendsto F.g (𝓝 0) (𝓝 y) := by
    simpa only [F.zero] using F.cont.self_of_nhds.tendsto
  have near := (F.cont.and (ht.eventually (e.open_source.eventually_mem hx))).and
    (ht.eventually (eventually_all.mpr hU))
  let W : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) × Cn d :=
    fun a => (fun i => a.1 i * U i (F.g a.2), (e (F.g a.2)).2)
  let u : Fin n → ℂ := fun i => U i (F.g 0)
  have hW : ∀ᶠ a in 𝓝 (0 : (Fin n → ℂ) × (Fin n → ℂ)),
      ContinuousAt W a ∧ (∀ i, U i (F.g a.2) ≠ 0) := by
    filter_upwards [(continuous_snd.tendsto (0 : (Fin n → ℂ) × (Fin n → ℂ))).eventually near]
      with a ha
    refine ⟨ContinuousAt.prodMk (continuousAt_pi.mpr fun i => ?_)
      (((e.regAt ha.1.2).continuousAt.comp ha.1.1).snd.comp continuousAt_snd), fun i => (ha.2 i).2.1⟩
    exact ((continuousAt_apply i _).comp continuousAt_fst).mul (((ha.2 i).1.comp ha.1.1).comp continuousAt_snd)
  have hW0 : W 0 = e y := by
    apply Prod.ext
    · rw [hz]
      funext i
      exact zero_mul _
    · change (e (F.g 0)).2 = _
      rw [F.zero]
  refine contract_units hc hg hv hv' (ψ ∘ W) u (fun i => (near.self_of_nhds.2 i).2.1) ?_ ?_ ?_
  · have openL : IsOpen (Arc.normalLocus e) := by
      simp only [Arc.normalLocus, Set.ofPred_and, Set.ofPred_forall]
      exact e.open_target.inter (isOpen_iInter_of_finite fun i =>
        isOpen_ne_fun ((continuous_apply i).comp continuous_fst) continuous_const)
    have hmem := hW.self_of_nhds.1.tendsto.eventually
      (e.open_target.eventually_mem (hW0.symm ▸ e.map_source hx))
    filter_upwards [hW,hmem] with a ha hm hn
    have hl : W a ∈ Arc.normalLocus e := ⟨hm,fun i => mul_ne_zero (hn i) (ha.2 i)⟩
    exact (hψ.continuousAt (openL.mem_nhds hl)).comp ha.1
  · filter_upwards [near,F.normal,F.lift] with p hp hn hL hne
    have he : W (p,p) = e (F.g p) := by
      refine Prod.ext (funext fun i => ?_) rfl
      rw [heq, (hp.2 i).2.2, hn i]
    rw [Function.comp_apply, he, ← hL hne]
    exact hback _ (by rw [hL hne]; exact hp.1.2)
  · filter_upwards with p _
    change ψ (p * u, (e (F.g 0)).2) = ψ (p * u, (e y).2)
    rw [F.zero]

private def axisPoint (n : ℕ) (h : 0 < R) : domain n R := by
  have hh := half_pos h
  refine ⟨(0,fun _ => ↑(R / 2)),by simpa using h,fun i => ⟨Complex.ofReal_ne_zero.mpr hh.ne',?_⟩⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] using half_lt_self h

/-- Genuine SNC slices with the same ordered branch ideals at the same
complex point give homotopic tori for *all* choices of the radii. -/
theorem normalTorus_change_chart [IsOpenImmersion j.hom]
    (hs : Y.π.SNCAt y.val.support D)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    (a : Fin n ≃ Scheme.Hom.active y.val.support D)
    (F : NormalGerm j D y (fun i => (a i).val) χ)
    (F' : NormalGerm j D y (fun i => (a i).val) χ')
    (hc : ContinuousOn χ (domain n R)) (hc' : ContinuousOn χ' (domain n S))
    (hv : v ∈ domain n R) (hv' : v' ∈ domain n S) :
    (normalTorus hc hv).Homotopic (normalTorus hc' hv') := by
  obtain ⟨w,d,e,hx,hz,hw,heq,hcomp⟩ := Arc.snc_coordinates y hs he a
  obtain ⟨ψ,hψ,_,_,hback⟩ := Arc.punctured_inverse j rfl y e hx hz hcomp
  let f : ℂ × (Fin n → ℂ) → (Fin n → ℂ) × Cn d := fun q => (q.2,(e y).2)
  have hf : Continuous f := continuous_snd.prodMk continuous_const
  have hf0 : f 0 = e y := Prod.ext hz.symm rfl
  have ht := (hf.tendsto 0).eventually (e.open_target.eventually_mem (hf0.symm ▸ e.map_source hx))
  obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp ht
  have hg : ContinuousOn (ψ ∘ f) (domain n t) := by
    refine hψ.comp hf.continuousOn fun q hq => ⟨hsub ?_,fun i => (hq.2 i).1⟩
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨hq.1,(pi_norm_lt_iff (x := q.2) ht).mpr fun i => (hq.2 i).2⟩
  have hb := fun p hp => (hback p hp).2
  have hv₀ := (axisPoint n ht).property
  exact (F.to_reference hc hv w e hx hz hw heq ψ hψ hb hg hv₀).trans
    (F'.to_reference hc' hv' w e hx hz hw heq ψ hψ hb hg hv₀).symm

variable {b₀ : O.ratPt}

/-- Coordinate and base-path independence, simultaneously for all branches. -/
theorem basedAxes_change_chart [IsOpenImmersion j.hom]
    (hs : Y.π.SNCAt y.val.support D)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    (a : Fin n ≃ Scheme.Hom.active y.val.support D)
    (F : NormalGerm j D y (fun i => (a i).val) χ)
    (F' : NormalGerm j D y (fun i => (a i).val) χ')
    (hc : ContinuousOn χ (domain n R)) (hc' : ContinuousOn χ' (domain n S))
    (hv : v ∈ domain n R) (hv' : v' ∈ domain n S)
    (r : Path b₀ (normalTorus hc hv 1)) (s : Path b₀ (normalTorus hc' hv' 1)) :
    ∃ g : FundamentalGroup O.ratPt b₀, ∀ i,
      g * basedAxes (normalTorus hc hv) r i = basedAxes (normalTorus hc' hv') s i * g :=
  basedAxes_homotopic (normalTorus_change_chart hs he a F F' hc hc' hv hv') r s

/-- Simultaneous conjugacy controls the products, including those with zero exponents. -/
theorem basedWord_homotopic {f g : C(Fin n → Circle, X)} (h : f.Homotopic g)
    (r : Path o (f 1)) (s : Path o (g 1)) (t : Fin n → ℕ) :
    ConjClasses.mk (word (basedAxes f r) t) = ConjClasses.mk (word (basedAxes g s) t) := by
  obtain ⟨a,ha⟩ := basedAxes_homotopic h r s
  have eq : (fun i => (MulAut.conj a).toMonoidHom (basedAxes f r i)) = basedAxes g s := by
    funext i
    change a * basedAxes f r i * a⁻¹ = _
    rw [ha i,mul_inv_cancel_right]
  refine ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨a,?_⟩)
  exact (map_word (MulAut.conj a).toMonoidHom (basedAxes f r) t).trans (by rw [eq])

/-- Tori in honest normal slices. There is no restriction on the parameter
of the torus or on the choice of the transverse equations. -/
def IsNormalTorus (j : O ⟶ Y) (D : ι → Y.X.IdealSheafData) (y : Y.ratPt)
    (l : Fin n → ι) (T : C(Fin n → Circle, O.ratPt)) : Prop :=
  ∃ (χ : ℂ × (Fin n → ℂ) → O.ratPt) (R : ℝ) (hc : ContinuousOn χ (domain n R))
    (v : ℂ × (Fin n → ℂ)) (hv : v ∈ domain n R),
    Nonempty (NormalGerm j D y l χ) ∧ T = normalTorus hc hv

/-- A whole neighbourhood in the fixed stratum has one homotopy class
of normal tori. In particular this produces a representative at its centre. -/
theorem locally_normalTorus [IsOpenImmersion j.hom] (hs : Y.π.SNCAt y.val.support D)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    (a : Fin n ≃ Scheme.Hom.active y.val.support D) :
    ∃ T, IsNormalTorus j D y (fun i => (a i).val) T ∧
      ∀ᶠ z in 𝓝 y, (∀ i, z.val.support ∈ (D (a i)).support) →
        ∀ T', IsNormalTorus j D z (fun i => (a i).val) T' → T'.Homotopic T := by
  obtain ⟨w,d,e,hx,hz,hw,heq,hcomp⟩ := Arc.snc_coordinates y hs he a
  obtain ⟨ψ,hψ,hl,_,hback⟩ := Arc.punctured_inverse j rfl y e hx hz hcomp
  obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let B := ball (e y).2 t
  have hB : (e y).2 ∈ B := Metric.mem_ball_self ht
  have inL (b : Cn d) (hb : b ∈ B) (q : ℂ × (Fin n → ℂ)) (hq : q ∈ domain n t) :
      (q.2,b) ∈ Arc.normalLocus e := by
    refine ⟨hsub ?_, fun i => (hq.2 i).1⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_,hb⟩
    rw [hz,dist_zero_right]
    exact (pi_norm_lt_iff (x := q.2) ht).mpr fun i => (hq.2 i).2
  let f (b : Cn d) := fun q : ℂ × (Fin n → ℂ) => ψ (q.2,b)
  have hf (b : Cn d) (hb : b ∈ B) : ContinuousOn (f b) (domain n t) :=
    hψ.comp (continuous_snd.prodMk continuous_const).continuousOn (inL b hb)
  let v₀ := (axisPoint n ht).val
  have h₀ : v₀ ∈ domain n t := (axisPoint n ht).property
  let T := normalTorus (hf _ hB) h₀
  refine ⟨T, ⟨f _,t,hf _ hB,v₀,h₀,?_,rfl⟩,?_⟩
  · exact normalGerm_of_inverse w e hx hz hw heq ht (fun p hp => hl _ (inL _ hB _ hp))
  have hm (b : Cn d) (hb : b ∈ B) : (normalTorus (hf b hb) h₀).Homotopic T := by
    obtain ⟨p,hp⟩ := ((convex_ball (e y).2 t).isPathConnected ⟨b,hb⟩).joinedIn _ hb _ hB
    let P : I × (Fin n → Circle) → (Fin n → ℂ) × Cn d :=
      fun q => (fun i => v₀.2 i * (q.2 i : ℂ),p q.1)
    have hP : Continuous P := by unfold P; fun_prop
    have hPt (q : I × (Fin n → Circle)) : P q ∈ Arc.normalLocus e :=
      inL _ (hp q.1) (v₀.1,fun i => v₀.2 i * (q.2 i : ℂ))
        ⟨h₀.1,fun i => ⟨mul_ne_zero (h₀.2 i).1 (q.2 i).coe_ne_zero,
          by simpa using (h₀.2 i).2⟩⟩
    refine ⟨⟨⟨ψ ∘ P,hψ.comp_continuous hP hPt⟩,fun θ => ?_,fun θ => ?_⟩⟩
    · simp [P,normalTorus,torus,f]
    · simp [P,T,normalTorus,torus,f]
  have hreg : ∀ᶠ x in 𝓝 y.val.support, ∀ i, Y.X.RegAt x (w i) ∧
      (D (a i)).stalk x = Ideal.span {w i x} :=
    eventually_all.mpr fun i => (hw i).1.eventually.and
      ((hs.fgAt _).eventually_eq (fgAt_span_singleton (hw i).1) (hw i).2)
  have hpt : Tendsto (fun z : Y.ratPt => z.val.support) (𝓝 y) (𝓝 y.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto y
  filter_upwards [hpt.eventually hreg, e.open_source.eventually_mem hx,
    (e.regAt hx).continuousAt.snd.tendsto.eventually (Metric.ball_mem_nhds _ ht)]
    with z hreg' hz' hb hact T' hT'
  obtain ⟨χ,R,hc,v,hv,⟨F⟩,rfl⟩ := hT'
  have hzero : (e z).1 = 0 := by
    funext i
    have hi := hact i
    rw [(D (a i)).mem_support_iff_stalk_ne_top, (hreg' i).2, Ne,
      Ideal.span_singleton_eq_top, ← z.val.eval_ne_zero_iff, not_ne_iff] at hi
    exact (heq _ i).trans hi
  exact (F.to_reference hc hv w e hz' hzero hreg' heq ψ hψ
    (fun p hp => (hback p hp).2) (hf _ hb) h₀).trans (hm _ hb)

/-- All choices of path from `o` are included. The set is empty if there
is no such path. -/
def torusClasses (o : X) (m : ℕ) (T : C(Fin n → Circle, X)) : Set (ConjClasses (FundamentalGroup X o)) :=
  {c | ∃ (p : Path o (T 1)) (a : Fin n → Fin m), c = ConjClasses.mk (boundaryWord (basedAxes T p) a)}

theorem torusClasses_finite (o : X) (m : ℕ) (T : C(Fin n → Circle, X)) :
    (torusClasses o m T).Finite := by
  by_cases h : Nonempty (Path o (T 1))
  · obtain ⟨p⟩ := h
    apply (Set.finite_range fun a : Fin n → Fin m => ConjClasses.mk
      (boundaryWord (basedAxes T p) a)).subset
    rintro _ ⟨q,a,rfl⟩
    exact ⟨a,basedWord_homotopic (.refl _) p q (fun i => (a i).val)⟩
  · apply Set.finite_empty.subset
    rintro _ ⟨p,_,_⟩
    exact (h ⟨p⟩).elim

theorem torusClasses_eq (o : X) (m : ℕ) {T T' : C(Fin n → Circle, X)} (h : T.Homotopic T') :
    torusClasses o m T = torusClasses o m T' := by
  have sub {f g : C(Fin n → Circle, X)} (hfg : f.Homotopic g) :
      torusClasses o m f ⊆ torusClasses o m g := by
    obtain ⟨H⟩ := hfg
    rintro _ ⟨p,a,rfl⟩
    exact ⟨p.trans (H.evalAt 1),a,basedWord_homotopic ⟨H⟩ p _ (fun i => (a i).val)⟩
  exact Set.Subset.antisymm (sub h) (sub h.symm)

/-- A prescribed set of active labels is a locally closed finite type scheme.
This includes the empty stratum, and the list of labels may be empty. -/
theorem activeStratum [Finite ι] (D : ι → Y.X.IdealSheafData) (l : Fin n → ι) :
    ∃ (A : SchFT ℂ) (i : A ⟶ Y), ∀ y : Y.ratPt,
      y ∈ Set.range i.pt ↔ ∀ u, y.val.support ∈ (D u).support ↔ u ∈ Set.range l := by
  let J := ⨆ a, D (l a)
  let B := Y.closedSub J
  let f : B ⟶ Y := Y.closedImm J
  let V : Set Y.X := ⋂ u : {u // u ∉ Set.range l}, ((D u.val).support : Set Y.X)ᶜ
  have hv : IsOpen V := isOpen_iInter_of_finite fun u => (D u.val).support.isClosed.isOpen_compl
  let U : B.X.Opens := ⟨f.hom ⁻¹' V,hv.preimage f.hom.continuous⟩
  have hJ (x : Y.X) : x ∈ Set.range f.hom ↔ ∀ a, x ∈ (D (l a)).support := by
    change x ∈ Set.range J.subschemeι ↔ _
    rw [range_subschemeι, support_iSup, TopologicalSpace.Closeds.coe_iInf, Set.mem_iInter]
    exact Iff.rfl
  let i := B.openImm U ≫ f
  have : IsImmersion i.hom := by unfold i; rw [SFT.comp_hom]; infer_instance
  refine ⟨_,i,fun y => ?_⟩
  rw [i.mem_range_analytic_pt]
  constructor
  · rintro ⟨z,hz⟩
    have hz' : f.hom z.val = y.val.support := hz
    have hV : y.val.support ∈ V := hz' ▸ (show f.hom z.val ∈ V from z.property)
    have ha := (hJ y.val.support).mp ⟨_,hz'⟩
    intro u
    refine ⟨fun hu => ?_,?_⟩
    · by_contra hn
      exact Set.mem_iInter.mp hV ⟨u,hn⟩ hu
    · rintro ⟨a,rfl⟩
      exact ha a
  · intro hy
    obtain ⟨z,hz⟩ := (hJ y.val.support).mpr fun a => (hy _).mpr ⟨a,rfl⟩
    have hz' : z ∈ U := by
      change f.hom z ∈ V
      rw [hz]
      exact Set.mem_iInter.mpr fun u hu => u.property ((hy _).mp hu)
    exact ⟨⟨z,hz'⟩,hz⟩

private theorem finite_union_locallyConstant {A : SchFT ℂ} {α : Type} (f : A.ratPt → Set α)
    (hf : IsLocallyConstant f) (hfin : ∀ x, (f x).Finite) : (⋃ x, f x).Finite := by
  have := ret_finite_components A
  let F := ZerothHomotopy.lift f (by
    intro x y p
    have h := (hf.comp_continuous p.continuous).apply_eq_of_preconnectedSpace 0 1
    simpa using h)
  have hF (c : ZerothHomotopy A.ratPt) : (F c).Finite := by
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective c
    exact hfin x
  apply (Set.finite_iUnion hF).subset
  exact Set.iUnion_subset fun x => Set.subset_iUnion F (ZerothHomotopy.mk x)

/-- The full set of bounded classes on one ordered stratum. -/
def stratumClasses (j : O ⟶ Y) (D : ι → Y.X.IdealSheafData) (b₀ : O.ratPt) (m : ℕ)
    (l : Fin n ↪ ι) : Set (ConjClasses (FundamentalGroup O.ratPt b₀)) :=
  {c | ∃ y : Y.ratPt, (∀ u, y.val.support ∈ (D u).support ↔ u ∈ Set.range l) ∧
    ∃ T, IsNormalTorus j D y l T ∧ c ∈ torusClasses b₀ m T}

/-- The algebraic stratum has finitely many analytic path components. On each
of them the whole set of bounded conjugacy classes is constant. -/
theorem stratumClasses_finite [IsOpenImmersion j.hom] (hs : Y.π.SNC D)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    (b₀ : O.ratPt) (m : ℕ) (l : Fin n ↪ ι) : (stratumClasses j D b₀ m l).Finite := by
  let : Finite ι := hs.finite
  obtain ⟨A,i,hi⟩ := activeStratum D l
  have act (x : A.ratPt) := (hi (i.pt x)).mp ⟨x,rfl⟩
  let a (x : A.ratPt) : Fin n ≃ Scheme.Hom.active (i.pt x).val.support D :=
    Equiv.ofBijective (fun u => ⟨l u,(act x _).mpr ⟨u,rfl⟩⟩) (by
      refine ⟨fun _ _ h => l.injective (congrArg Subtype.val h),fun u => ?_⟩
      obtain ⟨v,hv⟩ := (act x _).mp u.property
      exact ⟨v,Subtype.ext hv⟩)
  have loc (x : A.ratPt) : ∃ T, IsNormalTorus j D (i.pt x) l T ∧
      ∀ᶠ z in 𝓝 x, ∀ T', IsNormalTorus j D (i.pt z) l T' → T'.Homotopic T := by
    obtain ⟨T,hT,hloc⟩ := locally_normalTorus (hs.sncAt _) he (a x)
    refine ⟨T,hT,?_⟩
    filter_upwards [((i.continuous_pt _).tendsto x).eventually hloc] with z hz
    exact hz fun u => (act z _).mpr ⟨u,rfl⟩
  choose T hT hloc using loc
  have hc : IsLocallyConstant (fun x => torusClasses b₀ m (T x)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [hloc x] with z hz
    exact torusClasses_eq _ _ (hz _ (hT z))
  apply (finite_union_locallyConstant _ hc (fun x => torusClasses_finite _ _ (T x))).subset
  rintro c ⟨y,hy,T',hT',hc'⟩
  obtain ⟨x,rfl⟩ := (hi y).mpr hy
  have eq := torusClasses_eq b₀ m ((hloc x).self_of_nhds T' hT')
  exact Set.mem_iUnion.mpr ⟨x,eq ▸ hc'⟩

/-- A tuple of actual based axes, with its ordered branch ideals and centre.
The index does not retain a choice of cover or any finite quotient. -/
def SNCRealized (j : O ⟶ Y) (D : ι → Y.X.IdealSheafData)
    (δ : Fin n → FundamentalGroup O.ratPt b₀) : Prop :=
  ∃ (y : Y.ratPt) (a : Fin n ≃ Scheme.Hom.active y.val.support D) (T : C(Fin n → Circle, O.ratPt)),
    IsNormalTorus j D y (fun i => (a i).val) T ∧ ∃ p : Path b₀ (T 1), δ = basedAxes T p

/-- §4.3: arbitrary collections of genuine SNC tori, over all strata and
all orderings, have only finitely many conjugacy classes of bounded words. -/
theorem classes_snc [IsOpenImmersion j.hom] (hs : Y.π.SNC D)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    {L : Type} {k : L → ℕ} {T : (c : L) → Fin (k c) → FundamentalGroup O.ratPt b₀}
    (hT : ∀ c, SNCRealized j D (T c)) (m : ℕ) : (classes T m).Finite := by
  classical
  let : Finite ι := hs.finite
  let : Fintype ι := Fintype.ofFinite ι
  let N := Fintype.card ι
  apply (Set.finite_iUnion fun r : Fin (N+1) => Set.finite_iUnion fun l : Fin r.val ↪ ι =>
    stratumClasses_finite hs he b₀ m l).subset
  rintro _ ⟨⟨c,t⟩,rfl⟩
  obtain ⟨y,a,T',hT',p,hp⟩ := hT c
  let l : Fin (k c) ↪ ι := ⟨fun i => (a i).val, fun _ _ h => a.injective (Subtype.ext h)⟩
  have hn : k c ≤ N := by simpa [N] using Fintype.card_le_of_injective l l.injective
  refine Set.mem_iUnion.mpr ⟨⟨k c,Nat.lt_succ_of_le hn⟩, Set.mem_iUnion.mpr ⟨l, ?_⟩⟩
  refine ⟨y, ?_, T',hT',p,t,?_⟩
  · intro u
    constructor
    · intro h
      obtain ⟨i,hi⟩ := a.surjective ⟨u,h⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (a i).property
  · change ConjClasses.mk (boundaryWord (T c) t) = _
    rw [hp]

#print axioms locally_normalTorus
#print axioms stratumClasses_finite
#print axioms classes_snc
end
end Positive.PathGeneration.LocalSystem
