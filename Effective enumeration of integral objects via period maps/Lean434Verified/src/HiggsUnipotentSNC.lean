import HiggsUnipotentFrame
import HiggsSNCWeight

/-! # §4.3. Simultaneous unipotent correction on an SNC chart

The normal variables are `exp (-zᵢ)` and the other variables are unchanged.
Deck transitions will be computed from the actual marking, not provided as a
commuting family. Products of the one-variable gauges are taken in a fixed
order; only commutation with the crossed transition is needed for descent.
-/
noncomputable section
open Filter Topology Metric Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc
namespace Higgs.Plucker.Unipotent
variable {n : ℕ} {A : Finset (Fin n)} {ρ s : ℝ} {z t : Cn n}

/-- One positive circuit in one normal variable. -/
def step (i : Fin n) (z : Cn n) : Cn n := z + Pi.single i turn

@[simp] theorem step_self (i : Fin n) (z : Cn n) : step i z i = z i + turn := by
  simp [step]

theorem step_other {i j : Fin n} (h : j ≠ i) (z : Cn n) : step i z j = z j := by
  simp [step,h]

theorem step_comm (i j : Fin n) (z : Cn n) : step i (step j z) = step j (step i z) := by
  simp only [step,add_right_comm]

theorem step_mem {i : Fin n} (hi : i ∈ A) (hz : z ∈ logBox A ρ) : step i z ∈ logBox A ρ := by
  intro j
  by_cases e : j = i
  · subst j; simpa [logDomain,hi] using hz i
  · rw [step_other e]; exact hz j

theorem step_proj {i : Fin n} (hi : i ∈ A) (z : Cn n) :
    logProjection A (step i z) = logProjection A z := by
  funext j
  by_cases e : j = i
  · subst j; simp only [logProjection,ite_eq_left hi,step_self]; exact down_turn _
  · simp only [logProjection,step_other e]

/-- Descent from the generators; arbitrarily large positive or negative
windings in several variables are allowed simultaneously. -/
theorem box_principal {Y : Type} (g : Cn n → Y)
    (h : ∀ i ∈ A, ∀ z ∈ logBox A ρ, g (step i z) = g z) (hz : z ∈ logBox A ρ) :
    g (logBranch A (logProjection A z)) = g z := by
  let p := logBranch A (logProjection A z)
  let b (S : Finset (Fin n)) : Cn n := fun j ↦ if j ∈ S then p j else z j
  have aux (S : Finset (Fin n)) (hs : S ⊆ A) : b S ∈ logBox A ρ ∧ g (b S) = g z := by
    induction S using Finset.induction_on with
    | empty => simpa [b] using hz
    | @insert i S hi ih =>
      obtain ⟨hm,he⟩ := ih ((Finset.subset_insert _ _).trans hs)
      have ha := hs (Finset.mem_insert_self i S)
      let f (w : ℂ) : Cn n := Function.update (b S) i w
      have hf (w : ℂ) (hw : -Real.log ρ < w.re) : f w ∈ logBox A ρ := by
        intro j
        by_cases e : j = i
        · subst j; simpa [f,logDomain,ha] using hw
        · simpa only [f,Function.update_of_ne e] using hm j
      have hh (w : ℂ) (hw : -Real.log ρ < w.re) : g (f (w + turn)) = g (f w) := by
        have eq : f (w + turn) = step i (f w) := by
          funext j
          by_cases e : j = i
          · subst j; simp [f]
          · simp [f,step_other e,Function.update_of_ne e]
        rw [eq]; exact h i ha _ (hf w hw)
      have hc : -Real.log ρ < (z i).re := by simpa [logDomain,ha] using hz i
      have h₁ : f (z i) = b S := by
        rw [show z i = b S i by simp [b,hi]]; exact Function.update_eq_self _ _
      have h₂ : b (insert i S) = f (-Complex.log (down (z i))) := by
        funext j
        by_cases e : j = i
        · subst j; simp [b,p,f,logBranch,logProjection,down,ha]
        · simp [b,f,e]
      rw [h₂,eq_principal (c := -Real.log ρ) (fun w ↦ g (f w)) hh hc,h₁]
      exact ⟨hf _ (by simpa [down,Complex.log_re,Complex.norm_exp] using hc),he⟩
  have e : b A = p := by
    funext i
    by_cases hi : i ∈ A <;> simp [b,p,logBranch,logProjection,hi]
  exact (congrArg g e.symm).trans (aux A (Finset.Subset.refl A)).2

def boxBranch (A : Finset (Fin n)) (t w : Cn n) : Cn n :=
  fun i ↦ if i ∈ A then branch (t i) (w i) else w i

theorem boxBranch_analytic (ht : t ∈ sncBox A ρ) : AnalyticAt ℂ (boxBranch A t) t := by
  apply analyticAt_pi_iff.mpr
  intro i
  have hp := (ContinuousLinearMap.proj i : Cn n →L[ℂ] ℂ).analyticAt t
  by_cases hi : i ∈ A
  · simp only [boxBranch,ite_eq_left hi]; exact (branch_analytic ((ht i).2 hi)).comp (f := fun w : Cn n ↦ w i) hp
  · simp only [boxBranch,ite_eq_right hi]; exact hp

theorem boxBranch_proj (ht : t ∈ sncBox A ρ) {w : Cn n} (hw : w ∈ sncBox A ρ) :
    logProjection A (boxBranch A t w) = w := by
  funext i
  by_cases hi : i ∈ A
  · simp only [boxBranch,logProjection,ite_eq_left hi]; exact down_branch ((ht i).2 hi) ((hw i).2 hi)
  · simp [boxBranch,logProjection,hi]

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
local instance : Algebra ℚ (Module.End ℂ B) := Algebra.compHom _ (algebraMap ℚ ℂ)

theorem commute_log {U V : Module.End ℂ B} (hc : Commute U V) : Commute U (monodromyLog V) := by
  rw [monodromyLog,Polynomial.aeval_def,PowerSeries.eval₂_trunc_eq_sum_range]
  apply Commute.sum_right
  intro i _
  exact Commute.mul_right (show Commute U _ from (Algebra.commutes _ U).symm)
    ((hc.sub_right (.one_right _)).pow_right i)

theorem correct_comm {U V : Module.End ℂ B} (hc : Commute U V) (hv : IsNilpotent (V - 1))
    (w : ℂ) (v : B) : correct hv w (U v) = U (correct hv w v) := by
  have h : Commute U (IsNilpotent.exp ((w / turn) • monodromyLog V)) := by
    rw [IsNilpotent.exp_eq_sum (pow_nilpotencyClass ((monodromyLog_spec hv).1.smul (w / turn)))]
    apply Commute.sum_right
    intro i _
    exact (((commute_log hc).smul_right _).pow_right i).smul_right _
  exact DFunLike.congr_fun h.eq.symm v

variable {T : Fin n → Module.End ℂ B}

def orderedGauge (hu : ∀ i, IsNilpotent (T i - 1)) (z : Cn n) : List (Fin n) → B ≃ₗ[ℂ] B
  | [] => LinearEquiv.refl ℂ B
  | i :: l => (orderedGauge hu z l).trans (correct (hu i) (z i))

def gauge (A : Finset (Fin n)) (hu : ∀ i, IsNilpotent (T i - 1)) (z : Cn n) : B ≃ₗ[ℂ] B :=
  orderedGauge hu z A.toList

theorem gauge_step (hu : ∀ i, IsNilpotent (T i - 1)) (hc : ∀ i j, Commute (T i) (T j))
    {i : Fin n} (hi : i ∈ A) (z : Cn n) (v : B) :
    gauge A hu (step i z) v = T i (gauge A hu z v) := by
  have aux (l : List (Fin n)) (hl : l.Nodup) : orderedGauge hu (step i z) l v =
      if i ∈ l then T i (orderedGauge hu z l v) else orderedGauge hu z l v := by
    induction l with
    | nil => simp [orderedGauge]
    | cons j l ih =>
      obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
      simp only [orderedGauge,LinearEquiv.trans_apply,ih hl,List.mem_cons]
      by_cases e : j = i
      · subst j; simp [hj,correct_turn]
      · by_cases hm : i ∈ l <;> simp [hm,Ne.symm e,step_other e,correct_comm (hc i j)]
  simpa only [gauge,Finset.mem_toList,ite_eq_left hi] using aux A.toList A.nodup_toList

private def opTerm (U : Module.End ℂ B) (i : ℕ) : Module.End ℂ B :=
  (i.factorial : ℚ)⁻¹ • (monodromyLog U ^ i)

private theorem finite_correct {U : Module.End ℂ B} (hu : IsNilpotent (U - 1)) (z : ℂ) (v : B) :
    correct hu z v = ∑ i ∈ Finset.range (nilpotencyClass (monodromyLog U)),
      (z / turn) ^ i • opTerm U i v := by
  change IsNilpotent.exp ((z / turn) • monodromyLog U) v = _
  have hn := pow_nilpotencyClass (monodromyLog_spec hu).1
  rw [IsNilpotent.exp_eq_sum (k := nilpotencyClass (monodromyLog U))
    (by rw [smul_pow, hn, smul_zero]), LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_pow, smul_comm, LinearMap.smul_apply]; rfl

variable [FiniteDimensional ℂ B]
private theorem column_analytic {U : Module.End ℂ B} (hu : IsNilpotent (U - 1))
    {g : Cn n → ℂ} {v : Cn n → B} (hg : AnalyticAt ℂ g t) (hv : AnalyticAt ℂ v t) :
    AnalyticAt ℂ (fun w ↦ correct hu (g w) (v w)) t := by
  simp_rw [finite_correct]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (hg.div_const.fun_pow _).fun_smul
    ((LinearMap.toContinuousLinearMap (opTerm U i)).analyticAt _ |>.comp hv)

theorem gauge_analytic (hu : ∀ i, IsNilpotent (T i - 1)) {g : Cn n → Cn n} {v : Cn n → B}
    (A : Finset (Fin n)) (hg : AnalyticAt ℂ g t) (hv : AnalyticAt ℂ v t) :
    AnalyticAt ℂ (fun w ↦ gauge A hu (g w) (v w)) t ∧
    AnalyticAt ℂ (fun w ↦ (gauge A hu (g w)).symm (v w)) t := by
  unfold gauge
  induction A.toList generalizing v with
  | nil => exact ⟨hv,hv⟩
  | cons i l ih =>
    have hi := analyticAt_pi_iff.mp hg i
    simp only [orderedGauge,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,correct_symm]
    exact ⟨column_analytic (hu i) hi (ih hv).1, (ih (column_analytic (hu i) hi.neg hv)).2⟩

/-! ### One simultaneous majorant for the gauge and inverse -/

private def coefBound (U : Module.End ℂ B) (k : ℕ) (w : ℂ) : ℝ :=
  ∑ j ∈ Finset.range k, ‖LinearMap.toContinuousLinearMap (opTerm U j)‖ *
    (‖Complex.log w‖ / ‖turn‖) ^ j

private theorem coefBound_nonneg (U : Module.End ℂ B) (k : ℕ) (w : ℂ) : 0 ≤ coefBound U k w := by
  unfold coefBound; positivity

private theorem coefBound_le {U : Module.End ℂ B} (hu : IsNilpotent (U - 1)) (w : ℂ) (v : B) :
    let K := coefBound U (nilpotencyClass (monodromyLog U)) w
    ‖correct hu (-Complex.log w) v‖ ≤ K * ‖v‖ ∧ ‖(correct hu (-Complex.log w)).symm v‖ ≤ K * ‖v‖ := by
  intro K
  have hh (z : ℂ) (hz : ‖z‖ = ‖Complex.log w‖) : ‖correct hu z v‖ ≤ K * ‖v‖ := by
    unfold K
    rw [finite_correct,coefBound,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul,norm_pow,norm_div,hz,mul_comm ‖LinearMap.toContinuousLinearMap _‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((LinearMap.toContinuousLinearMap (opTerm U i)).le_opNorm v)
      (by positivity)
  rw [correct_symm,neg_neg]
  exact ⟨hh _ (norm_neg _),hh _ rfl⟩

def gaugeBound (T : Fin n → Module.End ℂ B) (t : Cn n) : List (Fin n) → ℝ
  | [] => 1
  | i :: l => coefBound (T i) (nilpotencyClass (monodromyLog (T i))) (t i) * gaugeBound T t l

theorem gaugeBound_nonneg (T : Fin n → Module.End ℂ B) (t : Cn n) (l : List (Fin n)) :
    0 ≤ gaugeBound T t l := by
  induction l with
  | nil => exact zero_le_one
  | cons i l ih => exact mul_nonneg (coefBound_nonneg _ _ _) ih

theorem gauge_bound (hu : ∀ i, IsNilpotent (T i - 1)) (A : Finset (Fin n)) (t : Cn n) (v : B) :
    ‖gauge A hu (logBranch A t) v‖ ≤ gaugeBound T t A.toList * ‖v‖ ∧
    ‖(gauge A hu (logBranch A t)).symm v‖ ≤ gaugeBound T t A.toList * ‖v‖ := by
  have aux (l : List (Fin n)) (hl : ∀ i ∈ l, i ∈ A) (v : B) :
      ‖orderedGauge hu (logBranch A t) l v‖ ≤ gaugeBound T t l * ‖v‖ ∧
      ‖(orderedGauge hu (logBranch A t) l).symm v‖ ≤ gaugeBound T t l * ‖v‖ := by
    induction l generalizing v with
    | nil => simp [orderedGauge,gaugeBound]
    | cons i l ih =>
      have hi := hl i (List.mem_cons_self (a := i) (l := l))
      specialize ih (fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))
      simp only [orderedGauge,gaugeBound,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
        logBranch,ite_eq_left hi]
      constructor
      · rw [mul_assoc]
        exact (coefBound_le (hu i) (t i) _).1.trans
          (mul_le_mul_of_nonneg_left (ih v).1 (coefBound_nonneg _ _ _))
      · rw [mul_comm _ (gaugeBound T t l),mul_assoc]
        exact (ih _).2.trans (mul_le_mul_of_nonneg_left (coefBound_le (hu i) (t i) v).2
          (gaugeBound_nonneg _ _ _))
  exact aux A.toList (fun _ h ↦ Finset.mem_toList.mp h) v

variable {X : Type*} {l : Filter X} {p : X → Cn n}

theorem radius_pos (hp : ∀ᶠ x in l, p x ∈ sncSubbox A s) :
    ∀ᶠ x in l, 0 < ∏ i ∈ A, ‖p x i‖ :=
  hp.mono fun _ hx ↦ Finset.prod_pos fun i hi ↦ norm_pos_iff.mpr ((hx i).2 hi)

theorem gaugeBound_slow (T : Fin n → Module.End ℂ B) (hp : ∀ᶠ x in l, p x ∈ sncSubbox A s) :
    Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (fun x ↦ gaugeBound T (p x) A.toList) := by
  let R := fun x ↦ ∏ i ∈ A, ‖p x i‖
  have hr := radius_pos hp
  have hb (i : ↥A) : ∀ᶠ x in l, 0 < ‖p x i.val‖ ∧ ‖p x i.val‖ ≤ s :=
    hp.mono fun _ hx ↦ ⟨norm_pos_iff.mpr ((hx i.val).2 i.property),(hx i.val).1⟩
  have aux (m : ↥A → ℝ) : Deng.Slow l R (fun x ↦ ∏ i : ↥A, (1 + |Real.log ‖p x i.val‖|) ^ m i) := by
    have eq (x) : R x = ∏ i : ↥A, ‖p x i.val‖ := Finset.prod_subtype A (fun _ ↦ Iff.rfl) _
    change Deng.Slow l (fun x ↦ R x) _
    simp only [eq]
    exact Deng.Slow.log_prod (r := fun (i : ↥A) x ↦ ‖p x i.val‖) (R := fun _ ↦ s) m hb
  have h1 : Deng.Slow l R (fun _ ↦ 1) := by simpa using aux fun _ ↦ 0
  have mulC {f : X → ℝ} (hf : Deng.Slow l R f) (hn : ∀ x, 0 ≤ f x) (c : ℝ) (hc : 0 ≤ c) :
      Deng.Slow l R (fun x ↦ c * f x) :=
    hf.bounded_mul (B := c + 1) (by positivity) (Eventually.of_forall fun _ ↦ (lt_add_one c).le)
      (Eventually.of_forall hn)
  have hl (i : Fin n) (hi : i ∈ A) : Deng.Slow l R (fun x ↦ ‖Complex.log (p x i)‖ / ‖turn‖) := by
    let j : ↥A := ⟨i,hi⟩
    have hlog : Deng.Slow l R (fun x ↦ 1 + |Real.log ‖p x i‖|) := by
      have hh := aux (fun k ↦ if k = j then 1 else 0)
      simpa [apply_ite,j] using hh
    have hπ : Deng.Slow l R (fun _ ↦ Real.pi) := by
      simpa using mulC h1 (fun _ ↦ zero_le_one) _ Real.pi_pos.le
    have hn : Deng.Slow l R (fun x ↦ ‖Complex.log (p x i)‖) := by
      apply (hlog.add hπ).mono
      exact Eventually.of_forall fun x ↦ (Complex.norm_le_abs_re_add_abs_im _).trans (by
        rw [Complex.log_re,Complex.log_im]
        exact add_le_add (le_add_of_nonneg_left zero_le_one) (Complex.abs_arg_le_pi _))
    simpa only [div_eq_inv_mul] using mulC hn (fun _ ↦ norm_nonneg _) ‖turn‖⁻¹ (by positivity)
  have hc (i : Fin n) (hi : i ∈ A) (k : ℕ) : Deng.Slow l R (fun x ↦ coefBound (T i) k (p x i)) := by
    have he (j : ℕ) : Deng.Slow l R (fun x ↦ (‖Complex.log (p x i)‖ / ‖turn‖) ^ j) := by
      induction j with
      | zero => simpa using h1
      | succ j ih =>
        simp_rw [pow_succ]
        exact ih.mul (hl i hi) hr (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun _ ↦ by positivity)
    induction k with
    | zero => exact h1.mono (Eventually.of_forall fun _ ↦ by simp [coefBound])
    | succ k ih =>
      simp only [coefBound,Finset.sum_range_succ]
      exact ih.add (mulC (he k) (fun _ ↦ by positivity) _ (norm_nonneg _))
  have hg (L : List (Fin n)) (hL : ∀ i ∈ L, i ∈ A) :
      Deng.Slow l R (fun x ↦ gaugeBound T (p x) L) := by
    induction L with
    | nil => exact h1
    | cons i L ih =>
      exact (hc i (hL i (by simp)) _).mul (ih fun j hj ↦ hL j (List.mem_cons_of_mem _ hj)) hr
        (Eventually.of_forall fun _ ↦ coefBound_nonneg _ _ _)
        (Eventually.of_forall fun _ ↦ gaugeBound_nonneg _ _ _)
  exact hg _ (fun _ h ↦ Finset.mem_toList.mp h)

variable {M : Model B} {q : Cn n → Flag M}

/-- A common majorant on each smaller closed outer box, slow for the
product equation along *any* approach, not only on curves. -/
theorem corrected_box_bound (hu : ∀ i, IsNilpotent (T i - 1))
    (hq : ∀ z ∈ logBox A ρ, HAt q z) (hs : 0 < s) (hsρ : s < ρ) :
    ∃ K : Cn n → ℝ, (∀ t, 0 ≤ K t) ∧
      (∀ t ∈ sncSubbox A s, ∀ v,
        hodgeNorm (q (logBranch A t)) (gauge A hu (logBranch A t) v) ≤ K t * ‖v‖ ∧
        ‖v‖ ≤ K t * hodgeNorm (q (logBranch A t)) (gauge A hu (logBranch A t) v)) ∧
      ∀ {X : Type*} {l : Filter X} {p : X → Cn n}, (∀ᶠ x in l, p x ∈ sncSubbox A s) →
        Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (K ∘ p) := by
  obtain ⟨C,hC,hb,hslow⟩ := exists_snc_slow_bound hq hs hsρ
  have hc (t) := zero_le_one.trans (hC t)
  refine ⟨fun t ↦ C t * gaugeBound T t A.toList,fun t ↦ mul_nonneg (hc t) (gaugeBound_nonneg _ _ _),?_,?_⟩
  · intro t ht v
    let w := gauge A hu (logBranch A t) v
    constructor
    · rw [mul_assoc]; exact (hb t ht w).1.trans (mul_le_mul_of_nonneg_left (gauge_bound hu A t v).1 (hc t))
    · have hh := (gauge_bound hu A t w).2
      unfold w at hh
      rw [LinearEquiv.symm_apply_apply] at hh
      change ‖v‖ ≤ C t * gaugeBound T t A.toList * _
      rw [mul_comm (C t),mul_assoc]
      exact hh.trans (mul_le_mul_of_nonneg_left (hb t ht w).2 (gaugeBound_nonneg _ _ _))
  · intro X l p hp
    exact (hslow hp).mul (gaugeBound_slow T hp) (radius_pos hp)
      (Eventually.of_forall fun _ ↦ hc _) (Eventually.of_forall fun _ ↦ gaugeBound_nonneg _ _ _)

/-- Genuine multivariate removability, with all faces and intersections tested.
No assertion of separate removability or boundedness is an input. -/
theorem corrected_box_extension (hu : ∀ i, IsNilpotent (T i - 1))
    (hq : ∀ z ∈ logBox A ρ, HAt q z) (hρ : 0 < ρ) {v : Cn n → B}
    (hv : AnalyticOnNhd ℂ v (sncBox A ρ)) :
    (∀ x ∈ interiorBox n ρ, (∏ i ∈ A, x i) = 0 →
      Deng.Slow (𝓝[offAxes A] x) (fun t ↦ ∏ i ∈ A, ‖t i‖)
        (fun t ↦ hodgeNorm (q (logBranch A t)) (gauge A hu (logBranch A t) (v t)))) ↔
    ∃ g, AnalyticOnNhd ℂ g (interiorBox n ρ) ∧ Set.EqOn g v (sncBox A ρ) ∧
      ∀ f, AnalyticOnNhd ℂ f (interiorBox n ρ) → Set.EqOn f v (sncBox A ρ) →
        Set.EqOn f g (interiorBox n ρ) := by
  refine Iff.trans ?_ (slow_snc_iff_extension hq hρ hv)
  refine forall_congr' fun x ↦ forall_congr' fun hx ↦ forall_congr' fun _ ↦ ?_
  obtain ⟨s,hxs,hsρ⟩ := exists_between ((pi_norm_lt_iff hρ).mpr hx)
  have hs := (norm_nonneg x).trans_lt hxs
  have ht := eventually_sncBox A (show x ∈ interiorBox n s from (pi_norm_lt_iff hs).mp hxs)
  have hp : ∀ᶠ t in 𝓝[offAxes A] x, t ∈ sncSubbox A s :=
    ht.mono fun _ h i ↦ ⟨(h i).1.le,(h i).2⟩
  refine Iff.trans ?_ (slow_snc_hodgeNorm_iff hq hs hsρ (p := fun t ↦ t) hp v).symm
  obtain ⟨K,hK,hb,hslow⟩ := corrected_box_bound hu hq hs hsρ
  have h := hslow (p := fun t ↦ t) hp
  have hr := radius_pos (p := fun t ↦ t) hp
  constructor
  · intro hh
    apply (h.mul hh hr (Eventually.of_forall fun _ ↦ hK _) (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)).mono
    exact hp.mono fun t ht ↦ (hb t ht (v t)).2
  · intro hh
    apply (h.mul hh hr (Eventually.of_forall fun _ ↦ hK _) (Eventually.of_forall fun _ ↦ norm_nonneg _)).mono
    exact hp.mono fun t ht ↦ (hb t ht (v t)).1

end Higgs.Plucker.Unipotent

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback

/-! ### The actual reduced divisor and the Deng stalk -/
namespace PolyDisc
open LocalFrames

/-- Keep the local reduced equation when choosing the crossing chart.  The
same product works at *all* centres of the patch. In particular no comparison
between an arbitrary analytic chart and an algebraic equation is assumed. -/
theorem exists_weight_crossingChart {Z A : SchFT ℂ} (j : A ⟶ Z) [IsOpenImmersion j.hom]
    {ι : Type} [Fintype ι] {D : ι → Z.X.IdealSheafData} {y : Z.ratPt} {n : ℕ}
    (hs : Z.π.SNC D) (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    (a : Fin n ≃ Scheme.Hom.active y.val.support D) {N : Set Z.ratPt} (hN : N ∈ 𝓝 y) :
    ∃ C : CrossingChart j D y (fun i ↦ (a i).val), C.patch ⊆ N ∧
      (∀ x ∈ C.patch, x.val.support ∉ (Set.range j.hom)ᶜ ↔ ∀ i, (C.e x).1 i ≠ 0) ∧
      ∀ x ∈ C.patch, ∃ b : Deng.Equation (Set.range j.hom)ᶜ x,
        ∀ z ∈ C.patch, b.radius z = ∏ i, ‖(C.e z).1 i‖ := by
  obtain ⟨w,d,e,hx,hz,hw,heq,hcomp⟩ := Arc.snc_coordinates y (hs.sncAt _) he a
  obtain ⟨q,_,hradius⟩ := normal_equation hs he a hw
  let W := N ∩ q.logLocus (fun z ↦ (e z).1)
  have hW : W ∈ 𝓝 y := inter_mem hN (q.logLocus_mem (regAt_fst.comp (e.regAt hx)))
  obtain ⟨u,hu,hl,_,hb⟩ := Arc.punctured_inverse j rfl y e hx hz hcomp
  have hN' : e.symm ⁻¹' W ∈ 𝓝 (e y) := (e.symm_regAt (e.map_source hx)).continuousAt.preimage_mem_nhds
    (by rw [e.left_inv hx]; exact hW)
  obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hx)) hN')
  let b := (e y).2
  have hr : tube n b t ⊆ e.target ∩ e.symm ⁻¹' W := by
    intro z h
    apply hsub
    rw [mem_ball,Prod.dist_eq,max_lt_iff,hz,dist_zero_right]
    exact ⟨(pi_norm_lt_iff ht).mpr h.1,h.2⟩
  have htgt : tube n b t ⊆ e.target := fun _ h ↦ (hr h).1
  have hin : starTube n b t ⊆ Arc.normalLocus e :=
    fun _ h ↦ ⟨htgt (starTube_subset h),fun i ↦ (h.1 i).1⟩
  have hc := hu.mono hin
  have hp : HolOn u (starTube n b t) := by
    intro z h
    obtain ⟨c,hc',he',_⟩ := (j.holIsoAt_pt (u z)).exists_chart_subset Filter.univ_mem
    have ht' : e.symm z ∈ c.target := by
      rw [← hl _ (hin h),← he']
      exact c.map_source hc'
    apply ((c.symm_regAt ht').comp (e.symm_regAt (hin h).1)).congr
    filter_upwards [open_starTube.eventually_mem h,
      (open_starTube.continuousOn_iff.mp hc h).eventually (c.open_source.eventually_mem hc')]
      with v hv hv'
    change c.symm (e.symm v) = u v
    rw [← hl _ (hin hv),← he']
    exact c.left_inv hv'
  have hw' (z) (h : z ∈ e.source) (h' : e z ∈ tube n b t) : z ∈ W := by
    have hz' : e.symm (e z) ∈ W := (hr h').2
    rwa [e.left_inv h] at hz'
  refine ⟨⟨d,e,hx,hz,t,ht,htgt,u,hp,fun z h ↦ hl _ (hin h),?_,?_⟩,
    fun z h ↦ (hw' z h.1 h.2).1,fun z h ↦ hcomp z h.1,?_⟩
  · intro x h h'
    obtain ⟨hn,he'⟩ := hb x h
    exact ⟨⟨fun i ↦ ⟨hn.2 i,h'.1 i⟩,h'.2⟩,he'⟩
  · intro s hs' hsρ
    let χ : ℂ × (Fin n → ℂ) → A.ratPt := fun p ↦ u (p.2,b)
    have hχ : ContinuousOn χ (domain n t) := hc.comp
      (continuous_snd.prodMk continuous_const).continuousOn (fun _ h ↦ ⟨h.2,mem_ball_self ht⟩)
    obtain ⟨g⟩ := normalGerm_of_inverse (j := j) (D := D) (l := fun i ↦ (a i).val)
      (χ := χ) w e hx hz hw heq ht (fun p h ↦ hl _ (hin ⟨h.2,mem_ball_self ht⟩))
    exact radiusTorus_normal hχ g hs' hsρ
  · intro x h
    obtain ⟨b',hb'⟩ := (hw' x h.1 h.2).2.2
    refine ⟨b',?_⟩
    intro z _
    have hrad : b'.radius z = q.radius z := by
      change ‖z.val.eval b'.a‖ = ‖z.val.eval q.a‖
      rw [hb']
    rw [hrad,hradius]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg norm (heq z i).symm

end PolyDisc


namespace Higgs.Plucker.Unipotent
open Deng
variable {n k : ℕ} {A : Finset (Fin n)} {ρ : ℝ} {M : Model (Cn k)}
    {T : Fin n → Module.End ℂ (Cn k)} (hu : ∀ i, IsNilpotent (T i - 1))

/-- Hilbert coordinates for the metric in the corrected, not the flat,
basis. The auxiliary isometry used by `hodgeMeter` is only pointwise. -/
def correctedMeter (A : Finset (Fin n)) (q : Cn n → Flag M) (t : Cn n) :
    Cn k →ₗ[ℂ] EuclideanSpace ℂ (Fin k) :=
  (hodgeMeter (q (logBranch A t))).comp (gauge A hu (logBranch A t)).toLinearMap

@[simp] theorem norm_correctedMeter (A : Finset (Fin n)) (q : Cn n → Flag M) (t : Cn n) (v : Cn k) :
    ‖correctedMeter hu A q t v‖ = hodgeNorm (q (logBranch A t)) (gauge A hu (logBranch A t) v) :=
  norm_hodgeMeter _ _

/-- The entire open chart is allowed: the smaller outer radius used for
estimates is chosen *after* fixing a centre, not as part of the chart. -/
theorem corrected_weight_basis {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt}
    (hD : SNC Y.π D) (hU : IsOpen U) {q : Cn n → Flag M} (hq : ∀ z ∈ logBox A ρ, HAt q z)
    (hρ : 0 < ρ) (t : Y.ratPt → Cn n) (hc : HolOn t U)
    (hi : ∀ x ∈ U, t x ∈ interiorBox n ρ)
    (ht : ∀ p : OffOn D U, t p.val.val ∈ sncBox A ρ)
    (he : ∀ y ∈ U, ∃ a : Equation D y, ∀ z ∈ U, a.radius z = ∏ i ∈ A, ‖t z i‖) :
    let m := fun p : OffOn D U ↦ correctedMeter hu A q (t p.val.val)
    ∃ hw : ∀ i, ZeroWeight m (flatColumn i),
      ∀ y, ∀ hy : y ∈ U, Function.Bijective (weightMap (fun i ↦ (hw i).near (hU.mem_nhds hy))) := by
  intro m
  let w := fun p : OffOn D U ↦ t p.val.val
  have bounds (y) (hy : y ∈ U) : ∃ K : OffOn D U → ℝ,
      (∀ b : Equation D y, Slow (punctOn D y U) (fun p ↦ b.radius p.val.val) K) ∧
      (∀ p, 0 ≤ K p) ∧ ∀ᶠ p in punctOn D y U, ∀ v,
        ‖m p v‖ ≤ K p * ‖v‖ ∧ ‖v‖ ≤ K p * ‖m p v‖ := by
    obtain ⟨δ,hδ,hδρ⟩ := exists_between ((pi_norm_lt_iff hρ).mpr (hi y hy))
    have hpos := (norm_nonneg _).trans_lt hδ
    have hδ' : t y ∈ interiorBox n δ := (pi_norm_lt_iff hpos).mp hδ
    have hp : ∀ᶠ p in punctOn D y U, w p ∈ sncSubbox A δ := by
      have hm := (hc hy).continuousAt.tendsto.comp ((punct_nhds D y).comp (punctOn_val D y U))
      filter_upwards [hm.eventually (open_interiorBox.eventually_mem hδ')] with p h i
      exact ⟨(h i).le,(ht p i).2⟩
    obtain ⟨K,hK,hb,hs⟩ := corrected_box_bound hu hq hpos hδρ
    refine ⟨K ∘ w,?_,fun p ↦ hK _,?_⟩
    · intro b
      obtain ⟨a,ha⟩ := he y hy
      rw [Slow.offOn_equation_iff hD.isClosed b a]
      have eq (p : OffOn D U) : a.radius p.val.val = ∏ i ∈ A, ‖w p i‖ := ha _ p.property
      simp only [eq]; exact hs hp
    · filter_upwards [hp] with p hp' v
      simp only [m,norm_correctedMeter]; exact hb _ hp' v
  have hw (i : Fin k) : ZeroWeight m (flatColumn i) := by
    refine ⟨fun _ _ ↦ regAt_const,fun y hy b ↦ ?_⟩
    obtain ⟨K,hs,_,hb⟩ := bounds y hy
    apply (hs b).mono
    filter_upwards [hb] with p hp
    simpa [flatColumn,Pi.norm_single] using (hp (flatColumn i p)).1
  refine ⟨hw,fun y hy ↦ ?_⟩
  constructor
  · intro u v h
    have heq := congrArg Subtype.val h
    rw [flat_weightMap_apply,flat_weightMap_apply] at heq
    funext i
    apply punctureHom_injective hD hU hy
    exact Germ.coe_eq.mpr ((Germ.coe_eq.mp heq).mono fun _ hp ↦ congrFun hp i)
  · rintro ⟨_,v,hv,rfl⟩
    obtain ⟨K,hs,hK,hb⟩ := bounds y hy
    have hn (b : Equation D y) : Slow (punctOn D y U) (fun p ↦ b.radius p.val.val) (norm ∘ v) := by
      apply ((hs b).mul (hv.2.self_of_nhds b)
        ((punctOn_val D y U).eventually ((punct_val D y).eventually (b.pos hD.isClosed)))
        (Eventually.of_forall hK) (Eventually.of_forall fun _ ↦ norm_nonneg _)).mono
      exact hb.mono fun p hp ↦ (hp (v p)).2
    have H (i : Fin k) := Slow.existsUnique_snc (f := fun p ↦ v p i) hD hU hy
      (hv.1.mono fun _ hp ↦ hp i) (fun b ↦ (hn b).mono
        (Eventually.of_forall fun p ↦ norm_le_pi_norm (v p) i))
    choose u hu' using fun i ↦ (H i).exists
    refine ⟨u,Subtype.ext ?_⟩
    rw [flat_weightMap_apply]
    exact Germ.coe_eq.mpr ((eventually_all.mpr hu').mono fun _ hp ↦ funext hp)

end Higgs.Plucker.Unipotent

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
    {n : ℕ} {A : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
open PolyDisc
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)

omit [FiniteDimensional ℂ B] in
private theorem box_change_eq {x : P.O.ratPt} (y z : r.V) (hy : r.v y = x) (hz : r.v z = x) :
    r.recoordinate a y z = (a.trans (LinearEquiv.baseChange ℝ ℂ N₀ N₀
      (r.frameChange ⟨y,hy⟩ ⟨z,hz⟩))).trans a.symm := by
  rw [r.frameChange_complex, recoordinate, markingToFibre, markingToFibre,
    r.coord_eq rfl hy, r.coord_eq rfl hz]
  rfl

omit [FiniteDimensional ℂ B] in
private theorem box_change_flat {X : Type} [TopologicalSpace X] {d : X → P.O.ratPt}
    {τ υ : X → r.V} (hτ : Continuous τ) (hυ : Continuous υ)
    (ht : ∀ x, r.v (τ x) = d x) (hv : ∀ x, r.v (υ x) = d x) :
    IsLocallyConstant (fun x ↦ r.recoordinate a (τ x) (υ x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(r.frameChange_locallyConstant hτ hυ ht hv).eventually_eq x] with y hy
  rw [r.box_change_eq a _ _ (ht y) (hv y), r.box_change_eq a _ _ (ht x) (hv x), hy]

/-- Constructed on the entire mixed log cover. No transition or bound is
included in these data. -/
structure BoxMarking (φ : Cn n → P.O.ratPt) (A : Finset (Fin n)) (ρ s : ℝ) where
  hs : 0 < s
  hsρ : s < ρ
  u : r.V
  σ : Cn n → r.V
  q : Cn n → Flag (r.markedModel h a u)
  cont : ContinuousOn σ (logBox A ρ)
  base : σ (logCenter A s) = u
  proj : ∀ z ∈ logBox A ρ, r.v (σ z) = φ (logProjection A z)
  fil : ∀ z ∈ logBox A ρ, (q z).fil = r.markedFil h a (σ z)
  horiz : ∀ z ∈ logBox A ρ, HAt q z

theorem boxMarking_nonempty (hp : HolOn φ (sncBox A ρ)) (hs : 0 < s) (hsρ : s < ρ) :
    Nonempty (r.BoxMarking h a φ A ρ s) := by
  obtain ⟨x,hx⟩ := F.B.onto (φ (logProjection A (logCenter A s)))
  obtain ⟨y,hy⟩ := F.C.surj (F.B.obj x)
  let w := (r.comparison.fiber x).symm ⟨y,hy⟩
  let u : r.v ⁻¹' {φ (logProjection A (logCenter A s))} :=
    ⟨w.val,(show r.v w.val = F.B.base x from w.property).trans hx⟩
  obtain ⟨σ,q,hσ,hb,hq⟩ := r.exists_logBox_marking h a hp (hs.trans hsρ) (logCenter_mem A hs hsρ) u
  exact ⟨⟨hs,hsρ,u.val,σ,q,hσ,hb,fun z hz ↦ (hq z hz).1,fun z hz ↦ (hq z hz).2.1,
    fun z hz ↦ (hq z hz).2.2⟩⟩

namespace BoxMarking
variable {r h a} (m : r.BoxMarking h a φ A ρ s)
local instance : Algebra ℚ (Module.End ℂ B) := Algebra.compHom _ (algebraMap ℚ ℂ)

def transition (i : Fin n) : Module.End ℂ B :=
  if i ∈ A then (r.recoordinate a m.u (m.σ (step i (logCenter A s)))).toLinearMap else 1

/-- Each generator acts by a constant transition on the entire cover. -/
theorem transition_eq {i : Fin n} (hi : i ∈ A) {z : Cn n} (hz : z ∈ logBox A ρ) :
    (r.recoordinate a (m.σ z) (m.σ (step i z))).toLinearMap = m.transition i := by
  let U := logBox A ρ
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp (logBox_convex A).isPreconnected
  have hl := r.box_change_flat a (d := fun w : U ↦ φ (logProjection A w.val))
    (τ := fun w ↦ m.σ w.val) (υ := fun w ↦ m.σ (step i w.val))
    (continuousOn_iff_continuous_domRestrict.mp m.cont)
    (m.cont.comp_continuous (continuous_subtype_val.add continuous_const)
      (fun w ↦ step_mem hi w.property))
    (fun w ↦ m.proj _ w.property) (fun w ↦ by rw [m.proj _ (step_mem hi w.property),step_proj hi])
  rw [transition,ite_eq_left hi,← m.base]
  exact congrArg LinearEquiv.toLinearMap (hl.apply_eq_of_preconnectedSpace ⟨z,hz⟩
    ⟨_,logCenter_mem A m.hs m.hsρ⟩)

theorem transition_apply {i : Fin n} (hi : i ∈ A) {z : Cn n} (hz : z ∈ logBox A ρ) (v : B) :
    m.transition i v = (r.markingToFibre a (m.σ (step i z))).symm (r.markingToFibre a (m.σ z) v) :=
  DFunLike.congr_fun (m.transition_eq hi hz).symm v

/-- Commutativity is a consequence of the two paths around a deck square,
including at intersections of arbitrarily many components. -/
theorem commute (i j : Fin n) : Commute (m.transition i) (m.transition j) := by
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ A
    · let z := logCenter A s
      have hz : z ∈ logBox A ρ := logCenter_mem A m.hs m.hsρ
      apply LinearMap.ext
      intro v
      rw [Module.End.mul_apply,Module.End.mul_apply,m.transition_apply hi (step_mem hj hz),
        m.transition_apply hj hz,m.transition_apply hj (step_mem hi hz),m.transition_apply hi hz,
        LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,step_comm i j]
    · rw [show m.transition j = 1 by simp [transition,hj]]; exact Commute.one_right _
  · rw [show m.transition i = 1 by simp [transition,hi]]; exact Commute.one_left _

theorem log_commute (i j : Fin n) :
    Commute (monodromyLog (m.transition i)) (monodromyLog (m.transition j)) :=
  commute_log (commute_log (m.commute j i)).symm

variable (hu : ∀ i, IsNilpotent (m.transition i - 1))

/-- A single frame on the punctured box with values in the anchored fibres. -/
def frame (t : Cn n) : B ≃ₗ[ℂ] E₀ :=
  (gauge A hu (logBranch A t)).trans (r.markingToFibre a (m.σ (logBranch A t)))

theorem frame_down {z : Cn n} (hz : z ∈ logBox A ρ) :
    m.frame hu (logProjection A z) = (gauge A hu z).trans (r.markingToFibre a (m.σ z)) := by
  apply box_principal (fun w ↦ (gauge A hu w).trans (r.markingToFibre a (m.σ w))) ?_ hz
  intro i hi w hw
  ext v
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,gauge_step hu m.commute hi,
    m.transition_apply hi hw,LinearEquiv.apply_symm_apply]

/-- The actual metric in the anchored fibre. -/
def meter (t : Cn n) (x : E₀) : ℝ :=
  hodgeNorm (m.q (logBranch A t)) ((r.markingToFibre a (m.σ (logBranch A t))).symm x)

theorem meter_down {z : Cn n} (hz : z ∈ logBox A ρ) (x : E₀) :
    m.meter (logProjection A z) x = hodgeNorm (m.q z) ((r.markingToFibre a (m.σ z)).symm x) := by
  let U := logBox A ρ
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp (logBox_convex A).isPreconnected
  have hy (y : Cn n) (hv : y ∈ U) : r.markedPairing b m.u = r.markedPairing b (m.σ y) := by
    rw [← m.base]
    exact ((r.markedPairing_flat h).comp_continuous
      (continuousOn_iff_continuous_domRestrict.mp m.cont)).apply_eq_of_preconnectedSpace
        ⟨_,logCenter_mem A m.hs m.hsρ⟩ ⟨y,hv⟩
  let w := logBranch A (logProjection A z)
  have ht := logProjection_mem (m.hs.trans m.hsρ) hz
  have hw : w ∈ U := logBranch_mem ht
  have hπ' : r.v (m.σ w) = φ (logProjection A z) := by rw [m.proj _ hw,show logProjection A w = _ from
    logProjection_branch ht]
  have hm := r.frameChange_matches h ⟨m.σ z,m.proj z hz⟩ ⟨m.σ w,hπ'⟩
  let e := r.recoordinate a (m.σ z) (m.σ w)
  have hc : Carries e (m.q z) (m.q w) := by
    intro j v
    rw [m.fil w hw,m.fil z hz,show e = _ from r.box_change_eq a _ _ (m.proj z hz) hπ']
    simp only [markedFil,Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    exact hm.step j (a v)
  have hi (v v' : B) : (r.markedModel h a m.u).h (e v) (e v') = (r.markedModel h a m.u).h v v' := by
    rw [r.markedModel_form,r.markedModel_form,show e = _ from r.box_change_eq a _ _ (m.proj z hz) hπ']
    conv_lhs => rw [hy w hw]
    conv_rhs => rw [hy z hz]
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact hm.pair (a v) (a v')
  have hx := hc.hodgeSq_eq hi ((r.markingToFibre a (m.σ z)).symm x)
  simp only [e,recoordinate,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] at hx
  exact congrArg Real.sqrt hx

private theorem branch_mem_box {t w : Cn n} (ht : t ∈ sncBox A ρ) (hw : w ∈ sncBox A ρ)
    (hρ : 0 < ρ) : boxBranch A t w ∈ logBox A ρ := by
  rw [← preimage_sncBox hρ,Set.mem_preimage,boxBranch_proj ht hw]; exact hw

/-- Comparison with an arbitrary continuous flat marking is locally a
constant linear change following the product of the analytic gauges. -/
theorem frame_germ {t : Cn n} (ht : t ∈ sncBox A ρ) {W : Set (Cn n)} (hW : W ∈ 𝓝 t)
    {τ : Cn n → r.V} (hτ : ContinuousOn τ W) (he : ∀ w ∈ W, r.v (τ w) = φ w) :
    ∃ d : B ≃ₗ[ℂ] B, ∀ᶠ w in 𝓝 t,
      (m.frame hu w).trans (r.markingToFibre a (τ w)).symm =
        (gauge A hu (boxBranch A t w)).trans d := by
  obtain ⟨ε,hε,hm⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (inter_mem
    ((sncBox_open A).mem_nhds ht) (boxBranch_analytic ht).eventually_analyticAt))
  let U := ball t ε
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_ball
  let y : U → Cn n := fun w ↦ boxBranch A t w.val
  have hy : Continuous y := by
    change Continuous (U.domRestrict (boxBranch A t))
    apply continuousOn_iff_continuous_domRestrict.mp
    exact fun w hw ↦ (hm hw).2.2.continuousAt.continuousWithinAt
  have hy' (w : U) : y w ∈ logBox A ρ := branch_mem_box ht (hm w.property).2.1 (m.hs.trans m.hsρ)
  have hl := r.box_change_flat a (d := fun w : U ↦ φ w.val)
    (τ := fun w ↦ m.σ (y w)) (υ := fun w ↦ τ w.val)
    (m.cont.comp_continuous hy hy')
    (hτ.comp_continuous continuous_subtype_val (fun w ↦ (hm w.property).1))
    (fun w ↦ by rw [m.proj _ (hy' w), show logProjection A (y w) = w.val from
      boxBranch_proj ht (hm w.property).2.1]) (fun w ↦ he _ (hm w.property).1)
  refine ⟨r.recoordinate a (m.σ (boxBranch A t t)) (τ t),?_⟩
  filter_upwards [ball_mem_nhds t hε] with w hw
  have hd := m.frame_down hu (branch_mem_box ht (hm hw).2.1 (m.hs.trans m.hsρ))
  rw [boxBranch_proj ht (hm hw).2.1] at hd
  have hf : r.recoordinate a (m.σ (boxBranch A t w)) (τ w) =
      r.recoordinate a (m.σ (boxBranch A t t)) (τ t) :=
    hl.apply_eq_of_preconnectedSpace ⟨w,hw⟩ ⟨t,mem_ball_self hε⟩
  rw [hd,← hf]; rfl

theorem frame_analytic {t : Cn n} (ht : t ∈ sncBox A ρ) {W : Set (Cn n)} (hW : W ∈ 𝓝 t)
    {τ : Cn n → r.V} (hτ : ContinuousOn τ W) (he : ∀ w ∈ W, r.v (τ w) = φ w)
    {v : Cn n → B} (hv : AnalyticAt ℂ v t) :
    AnalyticAt ℂ (fun w ↦ (r.markingToFibre a (τ w)).symm (m.frame hu w (v w))) t ∧
    AnalyticAt ℂ (fun w ↦ (m.frame hu w).symm (r.markingToFibre a (τ w) (v w))) t := by
  obtain ⟨d,hd⟩ := m.frame_germ hu ht hW hτ he
  have hb := boxBranch_analytic ht
  constructor
  · apply (((LinearMap.toContinuousLinearMap d.toLinearMap).analyticAt _).comp
      (gauge_analytic hu A hb hv).1).congr
    filter_upwards [hd] with w hw
    exact DFunLike.congr_fun hw.symm (v w)
  · apply (gauge_analytic hu A hb
      (((LinearMap.toContinuousLinearMap d.symm.toLinearMap).analyticAt _).comp hv)).2.congr
    filter_upwards [hd] with w hw
    exact DFunLike.congr_fun (congrArg LinearEquiv.symm hw.symm) (v w)

/-- Uniform on the whole preimage of the smaller mixed box, with no
restriction on the number of turns in *any* coordinate. -/
theorem frame_bound {δ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ) :
    ∃ K : Cn n → ℝ, (∀ t, 0 ≤ K t) ∧
      (∀ t ∈ sncSubbox A δ, ∀ z, logProjection A z = t → ∀ v,
        hodgeNorm (m.q z) (gauge A hu z v) ≤ K t * ‖v‖ ∧
        ‖v‖ ≤ K t * hodgeNorm (m.q z) (gauge A hu z v)) ∧
      ∀ {X : Type*} {l : Filter X} {p : X → Cn n}, (∀ᶠ x in l, p x ∈ sncSubbox A δ) →
        Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (K ∘ p) := by
  obtain ⟨K,hK,hb,hs⟩ := corrected_box_bound hu m.horiz hδ hδρ
  refine ⟨K,hK,?_,hs⟩
  intro t ht z hz v
  subst t
  have hm : z ∈ logBox A ρ := by
    rw [← preimage_sncBox (m.hs.trans m.hsρ)]
    exact fun i ↦ ⟨(ht i).1.trans_lt hδρ,(ht i).2⟩
  have H : m.meter (logProjection A z) (m.frame hu (logProjection A z) v) ≤ K (logProjection A z) * ‖v‖ ∧
      ‖v‖ ≤ K (logProjection A z) * m.meter (logProjection A z) (m.frame hu (logProjection A z) v) := by
    simpa only [meter,frame,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using hb _ ht v
  simpa only [m.meter_down hm,m.frame_down hu hm,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using H

end BoxMarking

/-- Intrinsic to the pulled back local system: locally analytic in a flat
chart, without assuming any extension, gauge, or growth property. -/
def HolBoxSection (φ : Cn n → P.O.ratPt) (A : Finset (Fin n)) (ρ : ℝ) (v : Cn n → E₀) : Prop :=
  ∀ t ∈ sncBox A ρ, ∃ (W : Set (Cn n)) (τ : Cn n → r.V), W ∈ 𝓝 t ∧ ContinuousOn τ W ∧
    (∀ w ∈ W, r.v (τ w) = φ w) ∧ AnalyticAt ℂ (fun w ↦ (r.markingToFibre a (τ w)).symm (v w)) t

namespace BoxMarking
variable {r h a} (m : r.BoxMarking h a φ A ρ s) (hu : ∀ i, IsNilpotent (m.transition i - 1))

theorem hol_iff (v : Cn n → E₀) : r.HolBoxSection a φ A ρ v ↔
    AnalyticOnNhd ℂ (fun t ↦ (m.frame hu t).symm (v t)) (sncBox A ρ) := by
  constructor
  · intro hv t ht
    obtain ⟨W,τ,hW,hτ,hc,ha⟩ := hv t ht
    simpa only [LinearEquiv.apply_symm_apply] using (m.frame_analytic hu ht hW hτ hc ha).2
  · intro hv t ht
    let W := {w | w ∈ sncBox A ρ ∧ AnalyticAt ℂ (boxBranch A t) w}
    have hW : W ∈ 𝓝 t := inter_mem ((sncBox_open A).mem_nhds ht) (boxBranch_analytic ht).eventually_analyticAt
    have hτ : ContinuousOn (m.σ ∘ boxBranch A t) W := m.cont.comp
      (fun _ hw ↦ hw.2.continuousAt.continuousWithinAt) (fun _ hw ↦ branch_mem_box ht hw.1 (m.hs.trans m.hsρ))
    have hc (w) (hw : w ∈ W) : r.v ((m.σ ∘ boxBranch A t) w) = φ w := by
      rw [Function.comp_apply,m.proj _ (branch_mem_box ht hw.1 (m.hs.trans m.hsρ)),boxBranch_proj ht hw.1]
    refine ⟨W,_,hW,hτ,hc,?_⟩
    simpa only [LinearEquiv.apply_symm_apply] using (m.frame_analytic hu ht hW hτ hc (hv t ht)).1

/-- The zero-weight sections for the actual metric are precisely the
holomorphic coefficients on the full box. These are unique on that box. -/
theorem zeroWeight_iff (v : Cn n → E₀) :
    (r.HolBoxSection a φ A ρ v ∧ ∀ x ∈ interiorBox n ρ, (∏ i ∈ A, x i) = 0 →
      Deng.Slow (𝓝[offAxes A] x) (fun t ↦ ∏ i ∈ A, ‖t i‖) (fun t ↦ m.meter t (v t))) ↔
    ∃ g : Cn n → B, AnalyticOnNhd ℂ g (interiorBox n ρ) ∧
      (∀ t ∈ sncBox A ρ, m.frame hu t (g t) = v t) ∧
      ∀ f, AnalyticOnNhd ℂ f (interiorBox n ρ) → (∀ t ∈ sncBox A ρ, m.frame hu t (f t) = v t) →
        Set.EqOn f g (interiorBox n ρ) := by
  let w := fun t ↦ (m.frame hu t).symm (v t)
  have eq (t : Cn n) : hodgeNorm (m.q (logBranch A t)) (gauge A hu (logBranch A t) (w t)) =
      m.meter t (v t) := by
    simp only [w,frame,meter,LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply]
  have eq' (f : Cn n → B) : (∀ t ∈ sncBox A ρ, m.frame hu t (f t) = v t) ↔ Set.EqOn f w (sncBox A ρ) := by
    exact ⟨fun h t ht ↦ (LinearEquiv.eq_symm_apply _).mpr (h t ht),
      fun h t ht ↦ (LinearEquiv.eq_symm_apply _).mp (h ht)⟩
  simp only [m.hol_iff hu,eq']
  have key (hw : AnalyticOnNhd ℂ w (sncBox A ρ)) :=
    corrected_box_extension hu m.horiz (m.hs.trans m.hsρ) hw
  simp only [eq] at key
  constructor
  · rintro ⟨hw,hg⟩; exact (key hw).mp hg
  · intro hg
    have hw : AnalyticOnNhd ℂ w (sncBox A ρ) := by
      obtain ⟨g,hg,he,_⟩ := hg
      apply AnalyticOnNhd.congr (sncBox_open A) _ he
      exact fun t ht ↦ hg t (fun i ↦ (ht i).1)
    exact ⟨hw,(key hw).mpr hg⟩

end BoxMarking

/-! ### The full mixed chart on a resolved sheet -/
namespace Mixed
variable {d : ℕ}

def split (n : ℕ) (c : Cn d) (t : Cn (n+d)) : Cn n × Cn d :=
  (fun i ↦ t (i.castAdd d),fun i ↦ t (i.natAdd n) + c i)

def join (c : Cn d) (x : Cn n × Cn d) : Cn (n+d) := Fin.append x.1 (fun i ↦ x.2 i - c i)

theorem join_split (c : Cn d) (t : Cn (n+d)) : join c (split n c t) = t := by
  simp only [join,split,add_sub_cancel_right,Fin.append_castAdd_natAdd]

theorem split_join (c : Cn d) (x : Cn n × Cn d) : split n c (join c x) = x := by
  ext i <;> simp [split,join,Fin.append_left,Fin.append_right]

theorem split_hol (c : Cn d) (t : Cn (n+d)) : HolAt (split n c) t := by
  apply RegAt.prodMk
  · exact regAt_pi.mpr fun i ↦ regAt_apply (i.castAdd d)
  · exact regAt_pi.mpr fun i ↦ (regAt_apply (i.natAdd n)).add regAt_const

theorem join_hol (c : Cn d) (x : Cn n × Cn d) : HolAt (join c) x := by
  apply regAt_pi.mpr
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [join,Fin.append_left]; exact (regAt_apply i).comp regAt_fst
  | right i =>
    simp only [join,Fin.append_right]; exact ((regAt_apply i).comp regAt_snd).sub regAt_const

theorem normal_mem (k : Fin n) : k.castAdd d ∈ normalAxes n d :=
  Finset.mem_image_of_mem (Fin.castAdd d) (Finset.mem_univ k)

theorem tangent_not_mem (k : Fin d) : k.natAdd n ∉ normalAxes n d := by
  intro hk
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hk
  have e : i.val = n + k.val := congrArg Fin.val he
  omega

theorem split_mem (c : Cn d) (hρ : 0 < ρ) {t : Cn (n+d)}
    (ht : t ∈ interiorBox (n+d) ρ) : split n c t ∈ tube n c ρ := by
  refine ⟨fun i ↦ ht _,?_⟩
  rw [mem_ball,dist_eq_norm]
  apply (pi_norm_lt_iff hρ).mpr
  intro i
  simpa [split] using ht (i.natAdd n)

theorem split_star (c : Cn d) (hρ : 0 < ρ) {t : Cn (n+d)}
    (ht : t ∈ sncBox (normalAxes n d) ρ) : split n c t ∈ starTube n c ρ :=
  ⟨fun i ↦ ⟨(ht _).2 (normal_mem i),(ht _).1⟩,(split_mem c hρ (t := t) (fun i ↦ (ht i).1)).2⟩

theorem join_mem {c : Cn d} (hρ : 0 < ρ) {x : Cn n × Cn d} (hx : x ∈ tube n c ρ) :
    join c x ∈ interiorBox (n+d) ρ := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [join,Fin.append_left] using hx.1 i
  | right i =>
    have h := hx.2
    rw [mem_ball,dist_eq_norm] at h
    simpa only [join,Fin.append_right,Pi.sub_apply] using (pi_norm_lt_iff hρ).mp h i

theorem join_star {c : Cn d} (hρ : 0 < ρ) {x : Cn n × Cn d} (hx : x ∈ starTube n c ρ) :
    join c x ∈ sncBox (normalAxes n d) ρ := by
  intro i
  refine ⟨join_mem hρ (starTube_subset hx) i,?_⟩
  intro hi
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
  simpa only [join,Fin.append_left] using (hx.1 k).1

/-- Slice in the actual log cover; all other normals take the common base
value and tangential coordinates take their chart centre. -/
def line (A : Finset (Fin n)) (s : ℝ) (i : Fin n) (w : ℂ) : Cn n :=
  Function.update (logCenter A s) i w

theorem line_cont (A : Finset (Fin n)) (s : ℝ) (i : Fin n) : Continuous (line A s i) := by
  apply continuous_pi
  intro j
  by_cases e : j = i
  · subst j; simp [line]; exact continuous_id
  · simp only [line,Function.update_of_ne e]; exact continuous_const

theorem line_mem {i : Fin n} (hi : i ∈ A) (hs : 0 < s) (hsρ : s < ρ) {w : ℂ}
    (hw : -Real.log ρ < w.re) : line A s i w ∈ logBox A ρ := by
  intro j
  by_cases e : j = i
  · subst j; simpa [line,logDomain,hi] using hw
  · simp only [line,Function.update_of_ne e]; exact logCenter_mem A hs hsρ j

theorem line_base {i : Fin n} (hi : i ∈ A) (s : ℝ) :
    line A s i (-Real.log s : ℝ) = logCenter A s := by
  unfold line
  have he : ((-Real.log s : ℝ) : ℂ) = logCenter A s i := by simp [logCenter,hi]
  rw [he,Function.update_eq_self]

theorem line_step {i : Fin n} (hi : i ∈ A) (s : ℝ) :
    line A s i ((-Real.log s : ℝ) + Unipotent.turn) = step i (logCenter A s) := by
  funext j
  by_cases e : j = i
  · subst j; simp [line,logCenter,hi]
  · simp only [line,Function.update_of_ne e,step_other e]

theorem split_line (c : Cn d) (hs : 0 < s) (k : Fin n) (w : ℂ) :
    split n c (logProjection (normalAxes n d) (line (normalAxes n d) s (k.castAdd d) w)) =
      ((fun i ↦ if i = k then down w else (s : ℂ)),c) := by
  apply Prod.ext
  · funext i
    by_cases e : i = k
    · subst i; simp [split,line,logProjection,normal_mem,down]
    · have he : i.castAdd d ≠ k.castAdd d := fun h ↦ e (Fin.ext (congrArg (fun j : Fin (n+d) ↦ j.val) h))
      simp [split,line,logProjection,logCenter,normal_mem,e,he,← Complex.ofReal_exp,Real.exp_log hs]
  · funext i
    have he : i.natAdd n ≠ k.castAdd d := fun h ↦ tangent_not_mem i (h.symm ▸ normal_mem k)
    simp [split,logProjection,logCenter,tangent_not_mem,line,he]
end Mixed

open LocalFrames
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)
    {y : D.Z.ratPt} (ι : Fin n ≃ Scheme.Hom.active y.val.support D.boundary.J)
    (C : CrossingChart D.w D.boundary.J y (fun i ↦ (ι i).val))

/-- Actual open part of the resolved SNC patch in mixed coordinates. -/
def crossingPlot (t : Cn (n+C.dim)) : P.O.ratPt :=
  (D.v ≫ π).pt (C.u (Mixed.split n (C.e y).2 t))

omit [IsOpenImmersion j.hom] in
theorem crossingPlot_hol : HolOn (crossingPlot D ι C) (sncBox (normalAxes n C.dim) C.radius) := by
  intro t ht
  exact ((D.v ≫ π).regAt_pt _).comp ((C.hol (Mixed.split_star _ C.pos ht)).comp
    (Mixed.split_hol (C.e y).2 t))

/-- The full-dimensional chart, not just the normal slice, including the
inverse relation with every point above the open part. -/
def crossingCoord (p : D.Z.ratPt) : Cn (n+C.dim) := Mixed.join (C.e y).2 (C.e p)

def crossingPoint (t : Cn (n+C.dim)) : D.Z.ratPt := C.e.symm (Mixed.split n (C.e y).2 t)

omit [IsOpenImmersion j.hom] in
theorem crossing_coord :
    crossingCoord D ι C y = 0 ∧ HolOn (crossingCoord D ι C) C.patch ∧
    HolOn (crossingPoint D ι C) (interiorBox (n+C.dim) C.radius) ∧
    Set.BijOn (crossingCoord D ι C) C.patch (interiorBox (n+C.dim) C.radius) ∧
    (∀ x, D.w.pt x ∈ C.patch → crossingCoord D ι C (D.w.pt x) ∈ sncBox (normalAxes n C.dim) C.radius ∧
      crossingPlot D ι C (crossingCoord D ι C (D.w.pt x)) = (D.v ≫ π).pt x) ∧
    ∀ t ∈ sncBox (normalAxes n C.dim) C.radius,
      D.w.pt (C.u (Mixed.split n (C.e y).2 t)) = crossingPoint D ι C t := by
  refine ⟨?_,fun _ hx ↦ (Mixed.join_hol _ _).comp (C.e.regAt hx.1),fun _ ht ↦
    (C.e.symm_regAt (C.range (Mixed.split_mem _ C.pos ht))).comp (Mixed.split_hol _ _),
    ⟨fun _ hx ↦ Mixed.join_mem C.pos hx.2,?_,?_⟩,?_,fun t ht ↦ C.left _ (Mixed.split_star _ C.pos ht)⟩
  · funext i
    cases i using Fin.addCases <;> simp [crossingCoord,Mixed.join,C.zero,Fin.append_left,Fin.append_right]
  · intro x hx p hp he
    have he' := congrArg (Mixed.split n (C.e y).2) he
    simp only [crossingCoord,Mixed.split_join] at he'
    exact C.e.injOn hx.1 hp.1 he'
  · intro t ht
    have hm := Mixed.split_mem (C.e y).2 C.pos ht
    refine ⟨_,C.symm_mem hm,?_⟩
    rw [crossingCoord,C.e.right_inv (C.range hm),Mixed.join_split]
  · intro x hx
    refine ⟨Mixed.join_star C.pos (C.coord hx).1,?_⟩
    rw [crossingPlot,crossingCoord,Mixed.split_join,(C.coord hx).2]

/-- Omitted components need no hypothesis: their transport is the identity.
Use the same based loop test as for `selected_axis_parallel`. -/
theorem omitted_axis_parallel (hs : 0 < s) (hsρ : s < C.radius) (k : Fin n)
    (hk : (ι k).val ∉ D.boundary.selected) :
    let γ := Path.Homotopic.Quotient.mk
      (transverseCircle (axisDisc_hol D ι C hs hsρ k).continuousOn hs hsρ)
    r.parallelC γ = 1 := by
  intro γ
  let d := axisProduct D ι C
  let g := (⟨(D.v ≫ π).pt,(D.v ≫ π).continuous_pt _⟩ : ContinuousMap D.C.ratPt P.O.ratPt).comp d
  let q := r.route (g (PolyDisc.base n hs hsρ))
  let δ := FundamentalGroup.map g (PolyDisc.base n hs hsρ) (axisClass hs hsρ k)
  let β := (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm δ
  have hn : r.axisReturn D ι C hs hsρ k = 1 :=
    (r.lifted_axis_eq_one_iff_omitted D ι hs hsρ d (C.torus hs hsρ) q k).mpr hk
  have ht : LoopTransport β δ := by
    let w := Path.Homotopic.Quotient.mk q
    refine ⟨q,?_⟩
    change (w.trans (δ.toPath.trans w.symm)).trans w = w.trans δ.toPath
    open Path.Homotopic.Quotient in rw [trans_assoc,trans_assoc,symm_trans,trans_refl]
  have ht' : LoopTransport δ (FundamentalGroup.fromPath γ) := by
    apply LoopTransport.of_pointwise (p := (PolyDisc.axis hs hsρ k).map g.continuous)
      (q := transverseCircle (axisDisc_hol D ι C hs hsρ k).continuousOn hs hsρ)
    intro t
    apply congrArg (D.v ≫ π).pt
    apply congrArg C.u
    refine Prod.ext ?_ rfl
    funext i
    change ((if i = k then Disc.generator hs hsρ else Path.refl (Disc.point hs hsρ)) t).val =
      if i = k then circle s t else (s : ℂ)
    split <;> rfl
  have hb : r.parallel β.toPath = 1 := by
    have he : r.parallel β.toPath = (r.axisReturn D ι C hs hsρ k).val := by
      rw [parallel,r.label_loop]; rfl
    rw [he,hn]; rfl
  obtain ⟨p,hp⟩ := ht.trans ht'
  have he := congrArg r.parallel hp
  rw [r.parallel_comp,r.parallel_comp,hb] at he
  have hr : r.parallel γ = 1 := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨w,rfl⟩ := (r.parallel (.mk p)).surjective v
    exact DFunLike.congr_fun he.symm w
  rw [parallelC,hr]
  apply LinearEquiv.toLinearMap_injective
  change LinearMap.baseChange ℂ (1 : Module.End ℝ N₀) = 1
  rw [LinearMap.baseChange_one]

local instance : Algebra ℚ (Module.End ℂ B) := Algebra.compHom _ (algebraMap ℚ ℂ)

private theorem log_one {R : Type} [Ring R] [Algebra ℚ R] : monodromyLog (1 : R) = 0 := by
  rw [monodromyLog,sub_self,Polynomial.aeval_def,PowerSeries.eval₂_trunc_eq_sum_range]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = 0
  · subst i; simp
  · rw [zero_pow hi,mul_zero]

omit [IsOpenImmersion j.hom] in
/-- Identify the transition of the single full-dimensional lift on the
chosen normal line with one circuit of its actual transverse disc. -/
theorem crossing_transition (m : r.BoxMarking h a (crossingPlot D ι C) (normalAxes n C.dim) C.radius s)
    (k : Fin n) :
    let γ := Path.Homotopic.Quotient.mk
      (transverseCircle (axisDisc_hol D ι C m.hs m.hsρ k).continuousOn m.hs m.hsρ)
    ∃ u : r.v ⁻¹' {axisDisc D ι C s k s}, u.val = m.u ∧
      m.transition (k.castAdd C.dim) = (r.recoordinate a u.val (r.hv.monodromy γ u).val).toLinearMap := by
  intro γ
  let i := k.castAdd C.dim
  let A := normalAxes n C.dim
  have hi : i ∈ A := Mixed.normal_mem k
  let l := Mixed.line A s i
  have hm (w : ℂ) (hw : -Real.log C.radius < w.re) : l w ∈ logBox A C.radius :=
    Mixed.line_mem hi m.hs m.hsρ hw
  have hπ (w : ℂ) (hw : -Real.log C.radius < w.re) :
      r.v (m.σ (l w)) = axisDisc D ι C s k (down w) := by
    rw [m.proj _ (hm w hw),crossingPlot]
    unfold l i A
    rw [Mixed.split_line _ m.hs]; rfl
  have hb : m.σ (l (-Real.log s : ℝ)) = m.u := by unfold l; rw [Mixed.line_base hi,m.base]
  have h₀ : r.v m.u = axisDisc D ι C s k s := by
    rw [← hb,hπ _ (by simp [Real.log_lt_log m.hs m.hsρ])]
    have hh : down (-Real.log s : ℝ) = (s : ℂ) := by
      rw [down,← Complex.ofReal_neg,neg_neg,← Complex.ofReal_exp,Real.exp_log m.hs]
    rw [hh]
  let u : r.v ⁻¹' {axisDisc D ι C s k s} := ⟨m.u,h₀⟩
  have he : (r.hv.monodromy γ u).val = m.σ (l ((-Real.log s : ℝ) + Unipotent.turn)) :=
    turn_endpoint r.hv (axisDisc_hol D ι C m.hs m.hsρ k).continuousOn m.hs m.hsρ u
      (lifted := m.σ ∘ l) (m.cont.comp (Mixed.line_cont A s i).continuousOn (fun w hw ↦ hm w hw)) hb hπ
  refine ⟨u,rfl,?_⟩
  unfold l at he
  rw [he,Mixed.line_step hi,BoxMarking.transition,ite_eq_left hi]

/-- The only unipotence inputs are the selected real based meridians, at
one radius. The logarithms detect exactly these components. -/
theorem crossing_unipotent (m : r.BoxMarking h a (crossingPlot D ι C) (normalAxes n C.dim) C.radius s)
    (hm : ∀ k, (ι k).val ∈ D.boundary.selected →
      IsNilpotent ((r.axisReturn D ι C m.hs m.hsρ k).val.toLinearMap - 1 : Module.End ℝ N₀)) :
    (∀ i, IsNilpotent (m.transition i - 1)) ∧
      ∀ k : Fin n, monodromyLog (m.transition (k.castAdd C.dim)) ≠ 0 ↔ (ι k).val ∈ D.boundary.selected := by
  have aux (k : Fin n) : IsNilpotent (m.transition (k.castAdd C.dim) - 1) ∧
      (monodromyLog (m.transition (k.castAdd C.dim)) ≠ 0 ↔ (ι k).val ∈ D.boundary.selected) := by
    obtain ⟨u,_,he⟩ := r.crossing_transition h a D ι C m k
    rw [he]
    let γ := Path.Homotopic.Quotient.mk
      (transverseCircle (axisDisc_hol D ι C m.hs m.hsρ k).continuousOn m.hs m.hsρ)
    by_cases hk : (ι k).val ∈ D.boundary.selected
    · obtain ⟨hc,hn⟩ := r.selected_axis_parallel D ι C m.hs m.hsρ k hk (hm k hk)
      exact ⟨r.recoordinate_unipotent a γ u hc,iff_of_true (r.recoordinate_log_ne_zero a γ u hc hn) hk⟩
    · have ho : r.parallelC γ = 1 := r.omitted_axis_parallel D ι C m.hs m.hsρ k hk
      have hid : (r.recoordinate a u.val (r.hv.monodromy γ u).val).toLinearMap = (1 : Module.End ℂ B) := by
        rw [r.box_change_eq a _ _ u.property (r.hv.monodromy γ u).property,
          r.frameChange_complex,r.coord_transport,ho]
        ext v
        change a.symm ((r.coord u).symm (r.coord u (a v))) = v
        simp
      rw [hid,sub_self,log_one]
      exact ⟨IsNilpotent.zero,iff_of_false (not_not.mpr rfl) hk⟩
  refine ⟨fun i ↦ ?_,fun k ↦ (aux k).2⟩
  by_cases hi : i ∈ normalAxes n C.dim
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    exact (aux k).1
  · rw [BoxMarking.transition,ite_eq_right hi,sub_self]; exact IsNilpotent.zero

/-! ### Descent to points of the resolved space -/

def crossingOpen (t : Cn (n+C.dim)) : D.C.ratPt := C.u (Mixed.split n (C.e y).2 t)

omit [IsOpenImmersion j.hom] in
theorem crossingOpen_hol : HolOn (crossingOpen D ι C) (sncBox (normalAxes n C.dim) C.radius) :=
  fun _ ht ↦ (C.hol (Mixed.split_star _ C.pos ht)).comp (Mixed.split_hol _ _)

omit [IsOpenImmersion j.hom] in
theorem crossing_inv {x : D.Z.ratPt} (hx : x ∈ C.patch) :
    crossingPoint D ι C (crossingCoord D ι C x) = x := by
  rw [crossingPoint,crossingCoord,Mixed.split_join,C.e.left_inv hx.1]

omit [IsOpenImmersion j.hom] in
theorem crossing_right {t : Cn (n+C.dim)} (ht : t ∈ interiorBox (n+C.dim) C.radius) :
    crossingPoint D ι C t ∈ C.patch ∧ crossingCoord D ι C (crossingPoint D ι C t) = t := by
  have hm := Mixed.split_mem (C.e y).2 C.pos ht
  exact ⟨C.symm_mem hm,by rw [crossingCoord,crossingPoint,C.e.right_inv (C.range hm),Mixed.join_split]⟩

omit [IsOpenImmersion j.hom] in
theorem crossing_open_right {t : Cn (n+C.dim)} (ht : t ∈ sncBox (normalAxes n C.dim) C.radius) :
    D.w.pt (crossingOpen D ι C t) ∈ C.patch ∧ crossingCoord D ι C (D.w.pt (crossingOpen D ι C t)) = t := by
  rw [show D.w.pt (crossingOpen D ι C t) = crossingPoint D ι C t from
    C.left _ (Mixed.split_star _ C.pos ht)]
  exact crossing_right D ι C (fun i ↦ (ht i).1)

omit [IsOpenImmersion j.hom] in
theorem crossing_open_inv {x : D.C.ratPt} (hx : D.w.pt x ∈ C.patch) :
    crossingCoord D ι C (D.w.pt x) ∈ sncBox (normalAxes n C.dim) C.radius ∧
    crossingOpen D ι C (crossingCoord D ι C (D.w.pt x)) = x := by
  exact ⟨Mixed.join_star C.pos (C.coord hx).1,by rw [crossingOpen,crossingCoord,Mixed.split_join,(C.coord hx).2]⟩

variable {k : ℕ} (e : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

/-- Holomorphic sections on the open part of the actual patch, tested in
local flat markings. The coefficient functions are ordinary holomorphic
functions of points of the sheet, not functions on the log cover. -/
def HolPatchSection (v : D.C.ratPt → E₀) : Prop :=
  ∀ x, D.w.pt x ∈ C.patch → ∃ (W : Set D.C.ratPt) (τ : D.C.ratPt → r.V),
    W ∈ 𝓝 x ∧ ContinuousOn τ W ∧ (∀ p ∈ W, r.v (τ p) = (D.v ≫ π).pt p) ∧
      HolAt (fun p ↦ (r.markingToFibre e (τ p)).symm (v p)) x

omit [IsOpenImmersion j.hom] in
theorem holPatch_iff (v : D.C.ratPt → E₀) :
    r.HolPatchSection D ι C e v ↔ r.HolBoxSection e (crossingPlot D ι C) (normalAxes n C.dim)
      C.radius (v ∘ crossingOpen D ι C) := by
  let f := crossingOpen D ι C
  let g := crossingCoord D ι C ∘ D.w.pt
  let P₀ := D.w.pt ⁻¹' C.patch
  let Q := sncBox (normalAxes n C.dim) C.radius
  have ho : IsOpen P₀ := C.open_patch.preimage (D.w.continuous_pt _)
  have hQ : IsOpen Q := sncBox_open _
  have hf : HolOn f Q := crossingOpen_hol D ι C
  have hg : HolOn g P₀ := fun _ hx ↦ ((crossing_coord D ι C).2.1 hx).comp (D.w.regAt_pt _)
  constructor
  · intro hv t ht
    obtain ⟨W,τ,hW,hτ,he,ha⟩ := hv (f t) (crossing_open_right D ι C ht).1
    exact ⟨Q ∩ f ⁻¹' W,τ ∘ f,inter_mem (hQ.mem_nhds ht) ((hf ht).continuousAt.preimage_mem_nhds hW),
      hτ.comp (hf.continuousOn.mono Set.inter_subset_left) (fun _ hw ↦ hw.2),
      fun _ hw ↦ he _ hw.2,(ha.comp (hf ht)).analyticAt⟩
  · intro hv x hx
    obtain ⟨ht,hx'⟩ := crossing_open_inv D ι C hx
    obtain ⟨W,τ,hW,hτ,he,ha⟩ := hv (g x) ht
    refine ⟨P₀ ∩ g ⁻¹' W,τ ∘ g,inter_mem (ho.mem_nhds hx) ((hg hx).continuousAt.preimage_mem_nhds hW),
      hτ.comp (hg.continuousOn.mono Set.inter_subset_left) (fun _ hw ↦ hw.2),?_,?_⟩
    · intro p hp
      exact (he _ hp.2).trans (congrArg (D.v ≫ π).pt (crossing_open_inv D ι C hp.1).2)
    · apply ((holAt_of_analyticAt ha).comp (hg hx)).congr
      filter_upwards [ho.mem_nhds hx] with p hp
      change (r.markingToFibre e (τ (g p))).symm (v (f (g p))) = _
      rw [show f (g p) = p from (crossing_open_inv D ι C hp).2]; rfl

omit [IsOpenImmersion j.hom] in
/-- Transport of the growth test in both directions. In particular the
filter on the left is the open part of the resolved space, not a chosen
sector or radial family. -/
theorem crossing_growth_iff (H : Cn (n+C.dim) → ℝ) :
    (∀ x ∈ C.patch, x ∉ Set.range D.w.pt →
      Deng.Slow (𝓝[Set.range D.w.pt] x) (fun p ↦ ∏ i, ‖(C.e p).1 i‖) (H ∘ crossingCoord D ι C)) ↔
    ∀ t ∈ interiorBox (n+C.dim) C.radius, (∏ i ∈ normalAxes n C.dim, t i) = 0 →
      Deng.Slow (𝓝[offAxes (normalAxes n C.dim)] t) (fun w ↦ ∏ i ∈ normalAxes n C.dim, ‖w i‖) H := by
  let N := normalAxes n C.dim
  let f := crossingPoint D ι C
  let g := crossingCoord D ι C
  have hh := crossing_coord D ι C
  have hg : HolOn g C.patch := hh.2.1
  have hf : HolOn f (interiorBox (n+C.dim) C.radius) := hh.2.2.1
  have he (x) : ∏ i ∈ N, ‖g x i‖ = ∏ i, ‖(C.e x).1 i‖ := by
    rw [prod_normalAxes]; simp only [g,crossingCoord,Mixed.join,Fin.append_left]
  have hm (x) (hx : x ∈ C.patch) : g x ∈ interiorBox (n+C.dim) C.radius := hh.2.2.2.1.mapsTo hx
  have hao (x) (hx : x ∈ C.patch) : x ∈ Set.range D.w.pt ↔ g x ∈ offAxes N := by
    constructor
    · rintro ⟨p,rfl⟩
      exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ ((crossing_open_inv D ι C hx).1 i).2 hi
    · intro hn
      have ht : g x ∈ sncBox N C.radius := fun i ↦ ⟨hm x hx i,Finset.prod_ne_zero_iff.mp hn i⟩
      exact ⟨_,(hh.2.2.2.2.2 _ ht).trans (crossing_inv D ι C hx)⟩
  constructor
  · intro hv t ht ht₀ ε hε
    obtain ⟨ht',he'⟩ := crossing_right D ι C ht
    have hn : f t ∉ Set.range D.w.pt := by
      intro h
      have hx := (hao _ ht').mp h
      change g (f t) ∈ offAxes N at hx
      rw [show g (f t) = t from he'] at hx; exact hx ht₀
    obtain ⟨c,hc,hb⟩ := hv _ ht' hn ε hε
    have hT : Tendsto f (𝓝[offAxes N] t) (𝓝[Set.range D.w.pt] (f t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(hf ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      exact (eventually_sncBox N ht).mono fun w hw ↦ ⟨_,hh.2.2.2.2.2 w hw⟩
    refine ⟨c,hc,?_⟩
    filter_upwards [hT.eventually hb,eventually_sncBox N ht] with w hw hw'
    change H (g (f w)) ≤ c * (∏ i, ‖(C.e (f w)).1 i‖) ^ (-ε) at hw
    rw [← he,show g (f w) = w from (crossing_right D ι C (t := w) (fun i ↦ (hw' i).1)).2] at hw
    exact hw
  · intro hv x hx hn ε hε
    have hz : (∏ i ∈ N, g x i) = 0 := not_ne_iff.mp (mt (hao x hx).mpr hn)
    obtain ⟨c,hc,hb⟩ := hv _ (hm x hx) hz ε hε
    have hT : Tendsto g (𝓝[Set.range D.w.pt] x) (𝓝[offAxes N] (g x)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(hg hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (C.open_patch.mem_nhds hx),self_mem_nhdsWithin] with y hy hy'
      exact (hao y hy).mp hy'
    refine ⟨c,hc,?_⟩
    filter_upwards [hT.eventually hb] with p hp
    rw [← he]; exact hp

omit [IsOpenImmersion j.hom] in
/-- Joint extension of coefficients, on the whole actual patch in the
resolved space. The extension is unique there, not just at the centre. -/
theorem patch_zeroWeight_iff
    (m : r.BoxMarking h e (crossingPlot D ι C) (normalAxes n C.dim) C.radius s)
    (hu : ∀ i, IsNilpotent (m.transition i - 1)) (v : D.C.ratPt → E₀) :
    (r.HolPatchSection D ι C e v ∧ ∀ x ∈ C.patch, x ∉ Set.range D.w.pt →
      Deng.Slow (𝓝[Set.range D.w.pt] x) (fun p ↦ ∏ i, ‖(C.e p).1 i‖)
        ((fun t ↦ m.meter t (v (crossingOpen D ι C t))) ∘ crossingCoord D ι C)) ↔
    ∃ g : D.Z.ratPt → Cn k, HolOn g C.patch ∧
      (∀ p, D.w.pt p ∈ C.patch → m.frame hu (crossingCoord D ι C (D.w.pt p)) (g (D.w.pt p)) = v p) ∧
      ∀ f, HolOn f C.patch →
        (∀ p, D.w.pt p ∈ C.patch → m.frame hu (crossingCoord D ι C (D.w.pt p)) (f (D.w.pt p)) = v p) →
        Set.EqOn f g C.patch := by
  rw [r.holPatch_iff D ι C e v,crossing_growth_iff D ι C]
  refine (m.zeroWeight_iff hu (v ∘ crossingOpen D ι C)).trans ?_
  let q := crossingCoord D ι C
  let p := crossingPoint D ι C
  let U := interiorBox (n+C.dim) C.radius
  let W := sncBox (normalAxes n C.dim) C.radius
  have hc := crossing_coord D ι C
  have hq (x) (hx : x ∈ C.patch) : q x ∈ U := hc.2.2.2.1.mapsTo hx
  have pull (f : D.Z.ratPt → Cn k) (hf : HolOn f C.patch) : AnalyticOnNhd ℂ (f ∘ p) U :=
    fun t ht ↦ ((hf (crossing_right D ι C ht).1).comp (hc.2.2.1 ht)).analyticAt
  have push (g : Cn (n+C.dim) → Cn k) (hg : AnalyticOnNhd ℂ g U) : HolOn (g ∘ q) C.patch :=
    fun x hx ↦ (holAt_of_analyticAt (hg _ (hq x hx))).comp (hc.2.1 hx)
  have lift (f : D.Z.ratPt → Cn k) (hf : ∀ x, D.w.pt x ∈ C.patch →
      m.frame hu (q (D.w.pt x)) (f (D.w.pt x)) = v x) :
      ∀ t ∈ W, m.frame hu t ((f ∘ p) t) = (v ∘ crossingOpen D ι C) t := by
    intro t ht
    obtain ⟨ht',ht''⟩ := crossing_open_right D ι C ht
    have H := hf _ ht'
    rw [show q (D.w.pt (crossingOpen D ι C t)) = t from ht'',
      show D.w.pt (crossingOpen D ι C t) = p t from hc.2.2.2.2.2 t ht] at H
    exact H
  have descend (g : Cn (n+C.dim) → Cn k) (hg : ∀ t ∈ W, m.frame hu t (g t) = (v ∘ crossingOpen D ι C) t) :
      ∀ x, D.w.pt x ∈ C.patch → m.frame hu (q (D.w.pt x)) ((g ∘ q) (D.w.pt x)) = v x := by
    intro x hx
    obtain ⟨ht,he⟩ := crossing_open_inv D ι C hx
    exact (hg _ ht).trans (congrArg v he)
  constructor
  · rintro ⟨g,hg,he,huniq⟩
    refine ⟨_,push g hg,descend g he,?_⟩
    intro f hf hfe x hx
    have H : f (p (q x)) = g (q x) := huniq _ (pull f hf) (lift f hfe) (hq x hx)
    rw [show p (q x) = x from crossing_inv D ι C hx] at H
    exact H
  · rintro ⟨f,hf,he,huniq⟩
    refine ⟨_,pull f hf,lift f he,?_⟩
    intro g hg hge t ht
    obtain ⟨ht',ht''⟩ := crossing_right D ι C ht
    have H : g (q (p t)) = f (p t) := huniq _ (push g hg) (descend g hge) ht'
    rw [show q (p t) = t from ht''] at H
    exact H

omit [IsOpenImmersion j.hom] in
/-- The same test written on the original open sheet; no continuation of
`v` to the boundary or choice of sector is involved. -/
theorem sheet_zeroWeight_iff
    (m : r.BoxMarking h e (crossingPlot D ι C) (normalAxes n C.dim) C.radius s)
    (hu : ∀ i, IsNilpotent (m.transition i - 1)) (v : D.C.ratPt → E₀) :
    (r.HolPatchSection D ι C e v ∧ ∀ x ∈ C.patch, x ∉ Set.range D.w.pt →
      Deng.Slow (Filter.comap D.w.pt (𝓝 x)) (fun p ↦ ∏ i, ‖(C.e (D.w.pt p)).1 i‖)
        (fun p ↦ m.meter (crossingCoord D ι C (D.w.pt p)) (v p))) ↔
    ∃ g : D.Z.ratPt → Cn k, HolOn g C.patch ∧
      (∀ p, D.w.pt p ∈ C.patch → m.frame hu (crossingCoord D ι C (D.w.pt p)) (g (D.w.pt p)) = v p) ∧
      ∀ f, HolOn f C.patch →
        (∀ p, D.w.pt p ∈ C.patch → m.frame hu (crossingCoord D ι C (D.w.pt p)) (f (D.w.pt p)) = v p) →
        Set.EqOn f g C.patch := by
  refine Iff.trans ?_ (r.patch_zeroWeight_iff h D ι C e m hu v)
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ forall_congr' fun hx ↦ forall_congr' fun _ ↦ ?_
  rw [nhdsWithin,← Filter.map_comap]
  have hv : ∀ᶠ p in Filter.comap D.w.pt (𝓝 x),
      v (crossingOpen D ι C (crossingCoord D ι C (D.w.pt p))) = v p := by
    filter_upwards [tendsto_comap.eventually (C.open_patch.eventually_mem hx)] with p hp
    exact congrArg v (crossing_open_inv D ι C hp).2
  constructor
  · intro hv'
    apply hv'.mono
    filter_upwards [hv] with p hp
    simp only [Function.comp_apply,hp,le_refl]
  · intro hv'
    refine Deng.Slow.mono (l := Filter.comap D.w.pt (𝓝 x)) (a := fun p ↦
      m.meter (crossingCoord D ι C (D.w.pt p))
        (v (crossingOpen D ι C (crossingCoord D ι C (D.w.pt p))))) hv' ?_
    filter_upwards [hv] with p hp
    rw [hp]

/-- Single-valued corrected basis and actual Hodge metric on an arbitrary
resolved crossing. The vector space coordinates are chosen internally. -/
theorem exists_unipotent_snc_frame (hs : 0 < s) (hsρ : s < C.radius)
    (hm : ∀ i, (ι i).val ∈ D.boundary.selected →
      IsNilpotent ((r.axisReturn D ι C hs hsρ i).val.toLinearMap - 1 : Module.End ℝ N₀)) :
    let k := finrank ℂ E₀
    let a₀ : Cn k ≃ₗ[ℂ] E₀ := (finBasis ℂ E₀).equivFun.symm
    let N := normalAxes n C.dim
    ∃ (m : r.BoxMarking h a₀ (crossingPlot D ι C) N C.radius s)
      (hu : ∀ i, IsNilpotent (m.transition i - 1)),
      (∀ i : Fin n, monodromyLog (m.transition (i.castAdd C.dim)) ≠ 0 ↔ (ι i).val ∈ D.boundary.selected) ∧
      (∀ z ∈ logBox N C.radius,
        m.frame hu (logProjection N z) = (gauge N hu z).trans (r.markingToFibre a₀ (m.σ z)) ∧
        ∀ x, m.meter (logProjection N z) x = hodgeNorm (m.q z) ((r.markingToFibre a₀ (m.σ z)).symm x)) ∧
      ∀ v : D.C.ratPt → E₀, (r.HolPatchSection D ι C a₀ v ∧ ∀ x ∈ C.patch, x ∉ Set.range D.w.pt →
        Deng.Slow (Filter.comap D.w.pt (𝓝 x)) (fun p ↦ ∏ i, ‖(C.e (D.w.pt p)).1 i‖)
          (fun p ↦ m.meter (crossingCoord D ι C (D.w.pt p)) (v p))) ↔
      ∃ g : D.Z.ratPt → Cn k, HolOn g C.patch ∧
        (∀ p, D.w.pt p ∈ C.patch → m.frame hu (crossingCoord D ι C (D.w.pt p)) (g (D.w.pt p)) = v p) ∧
        ∀ f, HolOn f C.patch →
          (∀ p, D.w.pt p ∈ C.patch → m.frame hu (crossingCoord D ι C (D.w.pt p)) (f (D.w.pt p)) = v p) →
          Set.EqOn f g C.patch := by
  intro k a₀ N
  obtain ⟨m⟩ := r.boxMarking_nonempty h a₀ (crossingPlot_hol D ι C) hs hsρ
  obtain ⟨hu,hn⟩ := r.crossing_unipotent h a₀ D ι C m hm
  exact ⟨m,hu,hn,fun _ hz ↦ ⟨m.frame_down hu hz,m.meter_down hz⟩,
    r.sheet_zeroWeight_iff h D ι C a₀ m hu⟩


open Deng

/-- Stalk and section conclusions for one and the same corrected frame. The
columns below are its coordinate vectors, with the metric pulled back along
that frame. The first clause identifies their norm on the actual open sheet. -/
def ResolvedWeight (m : r.BoxMarking h e (crossingPlot D ι C) (normalAxes n C.dim) C.radius s)
    (hu : ∀ i, IsNilpotent (m.transition i - 1)) : Prop :=
    let E := (Set.range D.w.hom)ᶜ
    let N := normalAxes n C.dim
    let t := crossingCoord D ι C
    let M' := fun p : OffOn E C.patch ↦ correctedMeter hu N m.q (t p.val.val)
    (∀ p : OffOn E C.patch, D.w.pt (crossingOpen D ι C (t p.val.val)) = p.val.val ∧
      ∀ v, ‖M' p v‖ = m.meter (t p.val.val) (m.frame hu (t p.val.val) v)) ∧
    ∃ hw : ∀ i, ZeroWeight M' (flatColumn i),
      (∀ z, ∀ hz : z ∈ C.patch,
        Function.Bijective (weightMap (fun i ↦ (hw i).near (C.open_patch.mem_nhds hz))) ∧
        ∀ v : OffOn E C.patch → Cn k, WeightNear M' z v ↔ ∃! a : Fin k → HolOs z,
          ∀ᶠ p in punctOn E z C.patch, (fun i ↦ (a i).rep p.val.val) = v p) ∧
      ∀ U : Set D.Z.ratPt, IsOpen U → ∀ jU : U ⊆ C.patch, ∀ v : OffOn E U → Cn k,
        ZeroWeight (restrictMetric jU M') v ↔
          ∃! g : U → Cn k, (∀ x, HolAt g x) ∧ g ∘ OffOn.base = v

/-- Choose the chart and all its defining equations *before* testing any
monodromy. At any permissible radius, unipotence of the selected real
returns suffices. No flat marking on the punctured patch is assumed. The
norm in the conclusion is the actual Hodge metric on columns of the
simultaneously descended frame. The same columns freely generate every
zero-weight stalk, and all subopens admit the unique coefficient extension. -/
theorem exists_resolved_unipotent_weight {W : Set D.Z.ratPt} (hW : W ∈ 𝓝 y) :
    let k := finrank ℂ E₀
    let a₀ : Cn k ≃ₗ[ℂ] E₀ := (finBasis ℂ E₀).equivFun.symm
    ∃ C : CrossingChart D.w D.boundary.J y (fun i ↦ (ι i).val), C.patch ⊆ W ∧
      ∀ {δ : ℝ} (hδ : 0 < δ) (hδρ : δ < C.radius),
      (∀ i, (ι i).val ∈ D.boundary.selected →
        IsNilpotent ((r.axisReturn D ι C hδ hδρ i).val.toLinearMap - 1 : Module.End ℝ N₀)) →
      let N := normalAxes n C.dim
      ∃ (m : r.BoxMarking h a₀ (crossingPlot D ι C) N C.radius δ)
        (hu : ∀ i, IsNilpotent (m.transition i - 1)),
        (∀ i : Fin n, monodromyLog (m.transition (i.castAdd C.dim)) ≠ 0 ↔ (ι i).val ∈ D.boundary.selected) ∧
        r.ResolvedWeight h D ι C a₀ m hu := by
  intro k a₀
  let E := (Set.range D.w.hom)ᶜ
  have := D.inc
  have hsnc : D.Z.π.SNC D.boundary.J := D.μ.over ▸ D.boundary.hs
  have hsup (z : D.Z.X) : z ∈ E ↔ ∃ i, z ∈ (D.boundary.J i).support := by
    unfold E
    rw [← complement_of_square D.square]
    exact D.boundary.support z
  have hE : SNC D.Z.π E := by
    unfold E
    rw [← complement_of_square D.square,← D.μ.over]
    exact D.snc
  obtain ⟨C',hsub,hoff,he⟩ := exists_weight_crossingChart D.w hsnc hsup ι hW
  refine ⟨C',hsub,?_⟩
  intro δ hδ hδρ hm N
  obtain ⟨m,hu,hn,_,_⟩ := r.exists_unipotent_snc_frame h D ι C' hδ hδρ hm
  refine ⟨m,hu,hn,?_⟩
  unfold ResolvedWeight
  intro E' N' t M'
  have hc := crossing_coord D ι C'
  have ht (p : OffOn E C'.patch) : t p.val.val ∈ sncBox N C'.radius := by
    have ho := (hoff _ p.property).mp p.val.property
    intro i
    refine ⟨hc.2.2.2.1.mapsTo p.property i,?_⟩
    intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    simpa only [t,crossingCoord,Mixed.join,Fin.append_left] using ho j
  have hr (z) (hz : z ∈ C'.patch) : ∃ b : Equation E z, ∀ x ∈ C'.patch,
      b.radius x = ∏ i ∈ N, ‖t x i‖ := by
    obtain ⟨b,hb⟩ := he _ hz
    refine ⟨b,fun x hx ↦ ?_⟩
    rw [hb x hx,prod_normalAxes]
    simp only [t,crossingCoord,Mixed.join,Fin.append_left]
  obtain ⟨hw,hb⟩ := corrected_weight_basis hu hE C'.open_patch m.horiz C'.pos t hc.2.1
    (fun _ hx ↦ hc.2.2.2.1.mapsTo hx) ht hr
  refine ⟨?_,hw,fun z hz ↦ ⟨hb z hz,weightNear_iff_unique_flat _ (hb z hz)⟩,
    fun _ hU jU ↦ zeroWeight_iff_unique_flat_on hE C'.open_patch hw hb hU jU⟩
  intro p
  refine ⟨(hc.2.2.2.2.2 _ (ht p)).trans (crossing_inv D ι C' p.property),?_⟩
  intro v
  simp only [M',N',norm_correctedMeter,BoxMarking.meter,BoxMarking.frame,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

end SelectedFrame.Restriction

end Positive.Active
end

#print axioms Positive.Active.Higgs.Plucker.Unipotent.gauge_step
#print axioms Positive.Active.Higgs.Plucker.Unipotent.corrected_box_extension
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.commute
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.log_commute
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.frame_down
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.meter_down
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.frame_analytic
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.frame_bound
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.zeroWeight_iff
#print axioms Positive.Active.SelectedFrame.Restriction.crossing_unipotent
#print axioms Positive.Active.SelectedFrame.Restriction.sheet_zeroWeight_iff
#print axioms Positive.Active.SelectedFrame.Restriction.exists_unipotent_snc_frame
#print axioms Positive.Active.PolyDisc.exists_weight_crossingChart
#print axioms Positive.Active.Higgs.Plucker.Unipotent.corrected_weight_basis
#print axioms Positive.Active.SelectedFrame.Restriction.exists_resolved_unipotent_weight
