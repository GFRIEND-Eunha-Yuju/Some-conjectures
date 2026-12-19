import DengRankCross

noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
namespace Higgs.Plucker.RankMixed
open Unipotent GeneralSNC RankDisk RankCross Transverse BaseGauge
attribute [local instance] charsFintype

/-! # Mixed primary blocks without an invariant filtration

The spectrum may split along any number of normal axes. Only *differences*
of weights have to be cleared by a finite cover. A common (possibly irrational)
weight does not affect a filtration step. On the cover, apply the Schwarz window
to the **sum** of the nilpotent polynomials, not to its projections. Descent uses
blockwise test rows and the strict inequality between the orders and the cover
degree; the limiting subspace upstairs need not be invariant either.
-/

variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B] {T : Fin n → Module.End ℂ B} {A : Finset (Fin n)}
  {i : Fin n} {ρ : ℝ} {D : ℕ}

/-- A finite grid translated independently in each normal direction. -/
structure Grid (T : Fin n → Module.End ℂ B) (A : Finset (Fin n)) (D : ℕ) where
  pos : 0 < D
  offset : Fin n → ℝ
  ord : Character T → Fin n → ℕ
  small : ∀ χ, ∀ j ∈ A, ord χ j < D
  clear : ∀ χ, ∀ j ∈ A, (ord χ j : ℝ) = D * (weight (χ.val j) - offset j)

def cover (A : Finset (Fin n)) (D : ℕ) (y : Cn n) : Cn n :=
  fun j ↦ if j ∈ A then y j ^ D else y j

def stretch (A : Finset (Fin n)) (D : ℕ) (z : Cn n) : Cn n :=
  fun j ↦ if j ∈ A then (D : ℂ) * z j else z j

theorem project_stretch (A : Finset (Fin n)) (D : ℕ) (z : Cn n) :
    logProjection A (stretch A D z) = cover A D (logProjection A z) := by
  funext j; by_cases h : j ∈ A
  · simp only [logProjection,cover,stretch,ite_eq_left h,← Complex.exp_nat_mul,mul_neg]
  · simp [logProjection,cover,stretch,h]

theorem cover_analytic (A : Finset (Fin n)) (D : ℕ) (y : Cn n) : AnalyticAt ℂ (cover A D) y := by
  apply analyticAt_pi_iff.mpr
  intro j; by_cases h : j ∈ A
  · simp only [cover,ite_eq_left h]; exact (analyticAt_pi_iff.mp analyticAt_id j).fun_pow _
  · simp only [cover,ite_eq_right h]; exact analyticAt_pi_iff.mp analyticAt_id j

theorem stretch_analytic (A : Finset (Fin n)) (D : ℕ) (z : Cn n) : AnalyticAt ℂ (stretch A D) z := by
  apply analyticAt_pi_iff.mpr
  intro j; by_cases h : j ∈ A
  · simp only [stretch,ite_eq_left h]; exact analyticAt_const.fun_mul (analyticAt_pi_iff.mp analyticAt_id j)
  · simp only [stretch,ite_eq_right h]; exact analyticAt_pi_iff.mp analyticAt_id j

theorem cover_mem (hD : 0 < D) {y : Cn n} (hy : y ∈ sncBox A (min 1 ρ)) :
    cover A D y ∈ sncBox A ρ := by
  intro j
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (hy j).1
  by_cases hj : j ∈ A
  · rw [cover,ite_eq_left hj,norm_pow]
    exact ⟨(pow_le_of_le_one (norm_nonneg _) h₁.le hD.ne').trans_lt h₂,
      fun _ ↦ pow_ne_zero _ ((hy j).2 hj)⟩
  · simp [cover,hj,h₂]

theorem stretch_mem (hD : 0 < D) (hρ : 0 < ρ) {z : Cn n} (hz : z ∈ logBox A (min 1 ρ)) :
    stretch A D z ∈ logBox A ρ := by
  rw [← preimage_sncBox hρ,Set.mem_preimage,project_stretch]
  exact cover_mem hD (logProjection_mem (lt_min one_pos hρ) hz)

variable (hc : ∀ j l, Commute (T j) (T l)) (hu : ∀ χ : Character T, ∀ j, ‖χ.val j‖ = 1)
  (c : Grid T A D)

/-- Holomorphic diagonal change on the cover. No branch choices. -/
def monoFactor (A : Finset (Fin n)) (b : Fin n → ℕ) (y : Cn n) : ℂ := ∏ j ∈ A, y j ^ b j

def diagonal (y : Cn n) : B →ₗ[ℂ] B :=
  (assemble hc).toLinearMap.comp (LinearMap.pi (fun χ ↦
    monoFactor A (c.ord χ) y • (component hc χ).toLinearMap))

theorem component_diagonal (χ : Character T) (y : Cn n) (v : B) :
    component hc χ (diagonal hc c y v) = monoFactor A (c.ord χ) y • component hc χ v := by
  change (assemble hc).symm (assemble hc _) χ = _
  rw [LinearEquiv.symm_apply_apply]; rfl

theorem diagonal_injective {y : Cn n} (hy : y ∈ sncBox A ρ) :
    Function.Injective (diagonal hc c y) := by
  intro v w he
  apply (assemble hc).symm.injective
  funext χ
  have e := congrArg (component hc χ) he
  rw [component_diagonal,component_diagonal] at e
  exact smul_right_injective _ (show monoFactor A (c.ord χ) y ≠ 0 from
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ ((hy j).2 hj)) e

theorem diagonal_analytic {y : Cn n} {v : Cn n → B} (hv : AnalyticAt ℂ v y) :
    AnalyticAt ℂ (fun t ↦ diagonal hc c t (v t)) y := by
  refine ((assemble hc).toLinearMap.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_pi_iff.mpr fun χ ↦ ?_)
  have h : AnalyticAt ℂ (monoFactor A (c.ord χ)) y := by
    unfold monoFactor
    exact Finset.analyticAt_fun_prod _ fun j _ ↦ (analyticAt_pi_iff.mp analyticAt_id j).fun_pow _
  exact h.fun_smul (((component hc χ).analyticAt _).comp hv)

/-- Only the nilpotent correction, now at arbitrary logarithmic arguments. -/
def polynomialPart (A : Finset (Fin n)) (z : Cn n) : B ≃ₗ[ℂ] B :=
  (assemble hc).symm.trans ((LinearEquiv.piCongrRight (fun χ : Character T ↦
    gauge A (fun j ↦ unip_nil hc χ j (char_ne hu χ j)) z)).trans (assemble hc))

theorem component_part (χ : Character T) (A : Finset (Fin n)) (z : Cn n) (v : B) :
    component hc χ (polynomialPart hc hu A z v) =
      gauge A (fun j ↦ unip_nil hc χ j (char_ne hu χ j)) z (component hc χ v) := by
  change (assemble hc).symm (polynomialPart hc hu A z v) χ = _
  rw [polynomialPart,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

def phase (c : Grid T A D) (z : Cn n) : ℂ :=
  ∏ j ∈ A, Complex.exp (-(c.offset j : ℂ) * ((D : ℂ) * z j))

omit [FiniteDimensional ℂ B] in
theorem phase_ne (z : Cn n) : phase c z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _

omit [FiniteDimensional ℂ B] in
theorem phase_step (_hi : i ∈ A) (z : Cn n) : ‖phase c (step i z)‖ = ‖phase c z‖ := by
  rw [phase,phase,norm_prod,norm_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  by_cases he : j = i
  · subst j; simp [Complex.norm_exp,Complex.mul_re]
  · rw [step_other he]

omit [FiniteDimensional ℂ B] in
theorem scalar_factor (χ : Character T) (z : Cn n) :
    scalar A χ.val (stretch A D z) = phase c z * monoFactor A (c.ord χ) (logProjection A z) := by
  rw [GeneralSNC.scalar,phase,monoFactor,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have he : (c.ord χ j : ℂ) = (D : ℂ) * ((weight (χ.val j) : ℂ) - (c.offset j : ℂ)) := by
    exact_mod_cast c.clear χ j hj
  rw [stretch,ite_eq_left hj,logProjection,ite_eq_left hj,← Complex.exp_nat_mul,← Complex.exp_add,he]
  congr 1; ring

theorem factor_gauge (z : Cn n) (v : B) :
    fullGauge hc hu A (stretch A D z) v = phase c z •
      polynomialPart hc hu A (stretch A D z) (diagonal hc c (logProjection A z) v) := by
  apply (assemble hc).symm.injective
  funext χ
  change component hc χ _ = component hc χ _
  rw [component_gauge,blockGauge_apply,scalar_factor c,map_smul,component_part,
    component_diagonal,map_smul,smul_smul]

section ProjectiveSpectrum

private theorem order_of_equal_powers {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hD : 0 < D) (he : x ^ D = y ^ D) (hle : weight y ≤ weight x) :
    ∃ b : ℕ, b < D ∧ (b : ℝ) = D * (weight x - weight y) := by
  have hp : Complex.exp ((D : ℂ) * (-(weight x : ℂ) * Unipotent.turn)) =
      Complex.exp ((D : ℂ) * (-(weight y : ℂ) * Unipotent.turn)) := by
    rw [Complex.exp_nat_mul,Complex.exp_nat_mul,weight_turn hx,weight_turn hy,he]
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hp
  have hm' : (m : ℝ) = D * (weight x - weight y) := by
    apply Complex.ofReal_injective
    push_cast
    apply mul_right_cancel₀ turn_ne
    unfold Unipotent.turn at hm ⊢
    linear_combination hm
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hm₀ : (0 : ℝ) ≤ m := hm'.symm ▸ mul_nonneg hd.le (sub_nonneg.mpr hle)
  have hm₁ : (m : ℝ) < D := by
    rw [hm']; exact mul_lt_of_lt_one_right hd (by linarith [(weight_range x).2,(weight_range y).1])
  have hnat : (m.toNat : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hm₀ : 0 ≤ m)
  refine ⟨m.toNat,?_,hnat.trans hm'⟩
  exact_mod_cast hnat.trans_lt hm₁

omit [FiniteDimensional ℂ B] in
include hu in
/-- A common power may have an arbitrary single eigenvalue on each axis.
It need not be the identity or even a root of unity. -/
theorem grid_of_equal_powers_aux (hD : 0 < D)
    (hp : ∀ χ ψ : Character T, ∀ j ∈ A, χ.val j ^ D = ψ.val j ^ D)
    (μ : Fin n → Character T) (hμ : ∀ j (χ : Character T), weight ((μ j).val j) ≤ weight (χ.val j)) :
    Nonempty (Grid T A D) := by
  have hex (χ : Character T) (j : Fin n) : ∃ b : ℕ, j ∈ A →
      b < D ∧ (b : ℝ) = D * (weight (χ.val j) - weight ((μ j).val j)) := by
    by_cases hj : j ∈ A
    · obtain ⟨b,hb⟩ := order_of_equal_powers (hu χ j) (hu (μ j) j) hD (hp χ (μ j) j hj) (hμ j χ)
      exact ⟨b,fun _ ↦ hb⟩
    · exact ⟨0,fun he ↦ (hj he).elim⟩
  choose b hb using hex
  exact ⟨⟨hD,fun j ↦ weight ((μ j).val j),b,fun χ j hj ↦ (hb χ j hj).1,
    fun χ j hj ↦ (hb χ j hj).2⟩⟩

include hu in
theorem grid_of_equal_powers (hD : 0 < D)
    (hp : ∀ χ ψ : Character T, ∀ j ∈ A, χ.val j ^ D = ψ.val j ^ D) :
    Nonempty (Grid T A D) := by
  cases isEmpty_or_nonempty (Character T) with
  | inl h => exact ⟨⟨hD,0,0,fun χ ↦ isEmptyElim χ,fun χ ↦ isEmptyElim χ⟩⟩
  | inr h =>
    choose μ _ hμ using fun j : Fin n ↦ Finset.exists_min_image Finset.univ
      (fun χ : Character T ↦ weight (χ.val j)) Finset.univ_nonempty
    exact grid_of_equal_powers_aux hu hD hp μ (fun j χ ↦ hμ j χ (Finset.mem_univ χ))
end ProjectiveSpectrum

section Polynomial
open private expansion from DengRankDisk
open private coefBound coefBound_le coefBound_nonneg from HiggsUnipotentSNC
local instance (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    Algebra ℚ (Module.End ℂ W) := Algebra.compHom _ (algebraMap ℚ ℂ)

/-- One degree for every transverse point and every input vector. In particular,
we do not require that the projections of the input lie in the filtration. -/
theorem slice_polynomial (hi : i ∈ A) (D : ℕ) :
    ∃ d : ℕ, ∀ (z : Cn n) (v : B), ∃ b : ℕ → B, ∀ w : ℂ,
      polynomialPart hc hu A (stretch A D (Function.update z i w)) v =
        ∑ l ∈ Finset.range d, (w/Unipotent.turn)^l • b l := by
  let k := fun χ : Character T ↦ nilpotencyClass (monodromyLog (unip hc χ i))
  let d := Finset.univ.sup k
  refine ⟨d,fun z v ↦ ?_⟩
  have hs (χ : Character T) : ∃ b : ℕ → B, ∀ w : ℂ,
      (component hc χ (polynomialPart hc hu A (stretch A D (Function.update z i w)) v) : B) =
        ∑ l ∈ Finset.range d, (w/Unipotent.turn)^l • b l := by
    obtain ⟨u,hg⟩ := gauge_slice (fun j ↦ unip_nil hc χ j (char_ne hu χ j))
      (unip_commute hc χ) hi (stretch A D z) (component hc χ v)
    obtain ⟨a,ha⟩ := expansion hc hu χ i u
    refine ⟨fun l ↦ if l < k χ then (D : ℂ)^l • a l else 0,fun w ↦ ?_⟩
    have e : stretch A D (Function.update z i w) =
        Function.update (stretch A D z) i ((D : ℂ) * w) := by
      funext j; by_cases hj : j = i
      · subst j; simp [stretch,hi]
      · simp [stretch,hj]
    rw [component_part,e,hg,ha]
    refine Eq.trans ?_ (Finset.sum_subset (s₁ := Finset.range (k χ))
      (Finset.range_mono (show k χ ≤ d from Finset.le_sup (f := k) (Finset.mem_univ χ))) ?_)
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      dsimp only
      rw [ite_eq_left (Finset.mem_range.mp hl),smul_smul, mul_div_assoc, mul_pow,mul_comm]
    · intro l hl hn; simp [show ¬ l < k χ by simpa using hn]
  choose a ha using hs
  refine ⟨fun l ↦ ∑ χ, a χ l,fun w ↦ ?_⟩
  refine (sum_components hc _).symm.trans ?_
  simp_rw [ha,Finset.smul_sum]; rw [Finset.sum_comm]

omit [FiniteDimensional ℂ B] in
private theorem repeat_correct {U : Module.End ℂ B} (hn : IsNilpotent (U - 1))
    (D : ℕ) (z : ℂ) (v : B) (K : ℝ) (hk : 0 ≤ K) (h : ∀ v, ‖correct hn z v‖ ≤ K * ‖v‖) :
    ‖correct hn ((D : ℂ) * z) v‖ ≤ K^D * ‖v‖ := by
  induction D with
  | zero =>
    change ‖IsNilpotent.exp (((↑(0 : ℕ) : ℂ) * z / Unipotent.turn) • monodromyLog U) v‖ ≤ _
    simp
  | succ D ih =>
    have he : correct hn ((↑(D+1 : ℕ) : ℂ) * z) v = correct hn z (correct hn (D * z) v) := by
      have hn' := (monodromyLog_spec hn).1
      change IsNilpotent.exp (((↑(D+1 : ℕ) : ℂ) * z / Unipotent.turn) • monodromyLog U) v = _
      rw [Nat.cast_succ,add_mul,one_mul,add_comm,add_div,add_smul,
        IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)
          (hn'.smul _) (hn'.smul _),Module.End.mul_apply]
      rfl
    rw [he,pow_succ',mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hk)

private theorem stretch_bound (hn : ∀ j, IsNilpotent (T j - 1)) (A : Finset (Fin n))
    (D : ℕ) (t : Cn n) (v : B) :
    ‖gauge A hn (stretch A D (logBranch A t)) v‖ ≤ gaugeBound T t A.toList ^ D * ‖v‖ ∧
    ‖(gauge A hn (stretch A D (logBranch A t))).symm v‖ ≤ gaugeBound T t A.toList ^ D * ‖v‖ := by
  have aux (l : List (Fin n)) (hl : ∀ i ∈ l, i ∈ A) (v : B) :
      ‖orderedGauge hn (stretch A D (logBranch A t)) l v‖ ≤ gaugeBound T t l ^ D * ‖v‖ ∧
      ‖(orderedGauge hn (stretch A D (logBranch A t)) l).symm v‖ ≤ gaugeBound T t l ^ D * ‖v‖ := by
    induction l generalizing v with
    | nil => simp [orderedGauge,gaugeBound]
    | cons j l ih =>
      have hj := hl j (List.mem_cons_self (a := j) (l := l))
      specialize ih (fun k hk ↦ hl k (List.mem_cons_of_mem _ hk))
      simp only [orderedGauge,gaugeBound,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
        stretch,logBranch,ite_eq_left hj,mul_pow]
      constructor
      · rw [mul_assoc]
        exact (repeat_correct (hn j) D _ _ _ (coefBound_nonneg _ _ _) (fun x ↦
          (coefBound_le (hn j) (t j) x).1)).trans
            (mul_le_mul_of_nonneg_left (ih v).1 (pow_nonneg (coefBound_nonneg _ _ _) _))
      · rw [mul_comm _ (gaugeBound T t l ^ D),mul_assoc,correct_symm,← mul_neg]
        exact (ih _).2.trans (mul_le_mul_of_nonneg_left
          (repeat_correct (hn j) D _ _ _ (coefBound_nonneg _ _ _) (fun x ↦ by
            rw [← correct_symm]; exact (coefBound_le (hn j) (t j) x).2))
          (pow_nonneg (gaugeBound_nonneg _ _ _) _))
  exact aux A.toList (fun _ h ↦ Finset.mem_toList.mp h) v

/-- A single logarithmic majorant suffices after the power substitution. -/
theorem moderate_stretch (A : Finset (Fin n)) (D : ℕ) (ρ : ℝ) :
    Moderate A ρ (fun y ↦ polynomialPart hc hu A (stretch A D (logBranch A y))) := by
  have bound (χ : Character T) : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ t, gaugeBound (unip hc χ) t A.toList ^ D ≤ C * logs A t ^ k := by
    obtain ⟨C,k,hC,hb⟩ := gaugeBound_logs (unip hc χ) A
    refine ⟨C^D,k*D,pow_pos hC _,fun t ↦ ?_⟩
    rw [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (gaugeBound_nonneg _ _ _) (hb t) _
  choose C k hC hb using bound
  let N := Finset.univ.sup k
  let J := ∑ χ, C χ * ‖component hc χ‖
  have hJ : 0 ≤ J := Finset.sum_nonneg fun χ _ ↦ mul_nonneg (hC χ).le (norm_nonneg (component hc χ))
  refine ⟨J+1,N,by positivity,Eventually.of_forall fun t v ↦ ?_⟩
  have hlog := one_le_logs A t
  have aux (w : B) (h : ∀ χ, ‖component hc χ w‖ ≤
      gaugeBound (unip hc χ) t A.toList ^ D * ‖component hc χ v‖) :
      ‖w‖ ≤ (J+1) * logs A t ^ N * ‖v‖ := by
    have h0 := zero_le_one.trans hlog
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (lt_add_one J).le (pow_nonneg h0 N)) (norm_nonneg v))
    calc
      ‖w‖ = ‖∑ χ : Character T, (component hc χ w : B)‖ := congrArg norm (sum_components hc w).symm
      _ ≤ _ := norm_sum_le _ _
      _ ≤ J * logs A t ^ N * ‖v‖ := by
        unfold J
        rw [Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_le_sum fun χ hχ ↦ ?_
        rw [Submodule.norm_coe,mul_right_comm (C χ),mul_assoc (C χ * _)]
        exact (h χ).trans (mul_le_mul ((hb χ t).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (Finset.le_sup (f := k) hχ)) (hC χ).le))
          ((component hc χ).le_opNorm v) (norm_nonneg _) (mul_nonneg (hC χ).le (pow_nonneg h0 N)))
  constructor
  · apply aux; intro χ; rw [component_part]; exact (stretch_bound _ A D t _).1
  · apply aux; intro χ
    have he := component_part hc hu χ A (stretch A D (logBranch A t))
      ((polynomialPart hc hu A (stretch A D (logBranch A t))).symm v)
    rw [LinearEquiv.apply_symm_apply] at he
    rw [← LinearEquiv.symm_apply_eq] at he
    rw [← he]
    exact (stretch_bound _ A D t _).2
end Polynomial

/-- The upstairs family is a holomorphic modification of the original one
on the punctured locus, even when none of the projections preserves a step. -/
def upstairs (E : Cn n → Submodule ℂ B) (y : Cn n) : Submodule ℂ B :=
  (E (cover A D y)).map (diagonal hc c y)

theorem upstairs_columns {E : Cn n → Submodule ℂ B} {d : ℕ} {y : Cn n}
    (hy : y ∈ sncBox A ρ) (he : HasColumns E d (cover A D y)) :
    HasColumns (upstairs hc c E) d y := by
  obtain ⟨v,hi,ha⟩ := he
  refine ⟨fun j w ↦ diagonal hc c w (v j (cover A D w)),
    hi.map' _ (LinearMap.ker_eq_bot.mpr (diagonal_injective hc c hy)),fun j ↦ ?_⟩
  have h := cover_analytic A D y
  refine ⟨diagonal_analytic hc c ((ha j).1.comp h),?_⟩
  filter_upwards [h.continuousAt.eventually (ha j).2] with w hw
  exact ⟨_,hw,rfl⟩

section Descent

private def root (A : Finset (Fin n)) (D : ℕ) (t : Cn n) : Cn n :=
  fun j ↦ if j ∈ A then Complex.exp (Complex.log (t j) / D) else t j

private theorem cover_root (hD : 0 < D) {t : Cn n} (ht : t ∈ sncBox A ρ) :
    cover A D (root A D t) = t := by
  funext j; by_cases hj : j ∈ A
  · rw [cover,ite_eq_left hj,root,ite_eq_left hj,← Complex.exp_nat_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hD.ne' : (D : ℂ) ≠ 0),Complex.exp_log ((ht j).2 hj)]
  · simp [cover,root,hj]

private theorem root_tendsto (A : Finset (Fin n)) (hD : 0 < D) (hρ : 0 < ρ) :
    Tendsto (root A D) (𝓝[sncBox A ρ] 0) (𝓝[sncBox A (min 1 ρ)] 0) := by
  have h : Tendsto (root A D) (𝓝[sncBox A ρ] 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hjt := ((continuous_apply j : Continuous (fun t : Cn n ↦ t j)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := sncBox A ρ))
    by_cases hj : j ∈ A
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hjt _ (pow_pos hε D)] with t ht he
      have e := congrFun (cover_root hD ht) j
      rw [cover,ite_eq_left hj] at e
      simp only [Pi.zero_apply,dist_zero_right] at he ⊢
      apply lt_of_pow_lt_pow_left₀ D hε.le
      rwa [← norm_pow,e]
    · simpa [root,hj] using hjt
  have hbox : interiorBox n (min 1 ρ) ∈ 𝓝 (0 : Cn n) := open_interiorBox.mem_nhds
    (fun j ↦ by simpa using lt_min one_pos hρ)
  refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩
  filter_upwards [h.eventually hbox] with t ht j
  exact ⟨ht j,fun hj ↦ by rw [root,ite_eq_left hj]; exact Complex.exp_ne_zero _⟩

private def exponent (D : ℕ) : ℝ := ((D - 1 : ℕ) : ℝ) / D

private theorem exponent_lt (hD : 0 < D) : exponent D < 1 := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  rw [exponent,div_lt_iff₀ hd,one_mul]
  exact_mod_cast (show D - 1 < D by omega)

omit [FiniteDimensional ℂ B] in
private theorem factor_lower (χ : Character T) {y : Cn n} (hy : y ∈ sncBox A (min 1 ρ)) :
    ‖∏ j ∈ A, cover A D y j‖ ^ exponent D ≤ ‖monoFactor A (c.ord χ) y‖ := by
  have h : ‖∏ j ∈ A, cover A D y j‖ = (∏ j ∈ A, ‖y j‖) ^ D := by
    rw [norm_prod,← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [cover,ite_eq_left hj,norm_pow]
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast c.pos.ne'
  rw [h,← Real.rpow_natCast_mul (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),exponent,
    mul_div_cancel₀ _ hD,Real.rpow_natCast,← Finset.prod_pow,monoFactor,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) ((lt_min_iff.mp (hy j).1).1.le)
    (Nat.le_sub_one_of_lt (c.small χ j hj))

private theorem diagonal_lower {y : Cn n} (hy : y ∈ sncBox A (min 1 ρ)) (v : B) :
    ‖∏ j ∈ A, cover A D y j‖ ^ exponent D * ‖v‖ ≤
      (∑ χ, ‖component hc χ‖) * ‖diagonal hc c y v‖ := by
  have h : ‖v‖ ≤ ∑ χ : Character T, ‖(component hc χ v : B)‖ :=
    (congrArg norm (sum_components hc v).symm).le.trans (norm_sum_le _ _)
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun χ _ ↦ ?_
  rw [Submodule.norm_coe]
  refine (mul_le_mul_of_nonneg_right (factor_lower c χ hy) (norm_nonneg _)).trans ?_
  rw [← norm_smul,← component_diagonal hc]
  exact (component hc χ).le_opNorm _

private theorem diagonal_rows (x : B) (hx : x ≠ 0) :
    ∃ (L : B →ₗ[ℂ] ℂ) (b : Fin n → ℕ), (∀ y v, L (diagonal hc c y v) = monoFactor A b y * L v) ∧
      L x ≠ 0 := by
  have hχ : ∃ χ, component hc χ x ≠ 0 := by
    by_contra! hall
    exact hx (by simpa [hall] using (sum_components hc x).symm)
  obtain ⟨χ,hχ⟩ := hχ
  obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hχ)
  refine ⟨f.toLinearMap.comp (component hc χ).toLinearMap,c.ord χ,?_,?_⟩
  · intro y v
    change f (component hc χ _) = _ * f (component hc χ _)
    rw [component_diagonal,map_smul,smul_eq_mul]
  · change f (component hc χ x) ≠ 0
    rw [hf]; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hχ)

/-- Descent does not require a split limiting flag. Choose homogeneous rows
*after* taking the upstairs limit. The largest possible pole downstairs has
order `(D-1)/D`, so the subpole theorem applies on the original box. -/
theorem descend_limit {d : ℕ} {E : Cn n → Submodule ℂ B} (hρ : 0 < ρ)
    (he : ∀ t ∈ sncBox A ρ, HasColumns E d t)
    (hd : finrank ℂ (limitSpan (𝓝[sncBox A (min 1 ρ)] (0 : Cn n)) (upstairs hc c E)) ≤ d) :
    finrank ℂ (limitSpan (𝓝[sncBox A ρ] (0 : Cn n)) E) = d := by
  obtain ⟨a,b,ha,hi⟩ := exists_separating_rows
    (fun (L : B →ₗ[ℂ] ℂ) (b : Fin n → ℕ) ↦ ∀ y v,
      L (diagonal hc c y v) = monoFactor A b y * L v)
    (by simp) (diagonal_rows hc c) _ hd
  obtain ⟨C,hC,hb⟩ := uniform_inverse _ hi
  let J := ∑ χ, ‖component hc χ‖
  have hJ : 0 ≤ J := Finset.sum_nonneg fun χ _ ↦ norm_nonneg (component hc χ)
  refine finrank_limitSpan_of_subpole (C := J * C) hρ (readout a d)
    (by filter_upwards [self_mem_nhdsWithin] with t ht using he t ht) (exponent_lt c.pos) ?_
  have ht := root_tendsto A c.pos hρ
  filter_upwards [self_mem_nhdsWithin,ht.eventually self_mem_nhdsWithin,ht.eventually hb]
    with t ht hy hL v hv
  let y := root A D t
  have e : cover A D y = t := cover_root c.pos ht
  have h₁ : ‖readout a d (diagonal hc c y v)‖ ≤ ‖readout a d v‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    change ‖a j.val (diagonal hc c y v)‖ ≤ _
    rw [ha,norm_mul]
    have h : ‖monoFactor A (b j.val) y‖ ≤ 1 := by
      rw [monoFactor,norm_prod]
      exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (lt_min_iff.mp (hy j).1).1.le
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (norm_le_pi_norm (readout a d v) j)
  have h₂ := hL (diagonal hc c y v) ⟨v,by rw [e]; exact hv,rfl⟩
  have h₃ := diagonal_lower hc c hy v
  rw [e] at h₃
  have hp : 0 < ‖∏ j ∈ A, t j‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr
    (fun j hj ↦ (ht j).2 hj))
  rw [Real.rpow_neg hp.le, mul_comm (J*C),mul_assoc,le_inv_mul_iff₀ (Real.rpow_pos_of_pos hp _)]
  rw [mul_assoc J]
  exact h₃.trans (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₁ hC.le)) hJ)
end Descent

section Window
variable {M : Model B} {q : Cn n → Flag M}

/-- A full turn upstairs is exactly `D` deck transformations downstairs. -/
private theorem stretched_step (hi : i ∈ A) (D : ℕ) (z : Cn n) :
    stretch A D (step i z) = (step i)^[D] (stretch A D z) := by
  have he (m : ℕ) (v : Cn n) : (step i)^[m] v = v + (m : ℂ) • Pi.single i Unipotent.turn := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply',ih,step,Nat.cast_succ,add_smul,one_smul,add_assoc]
  rw [he]
  funext j; by_cases hj : j = i
  · subst j; simp [stretch,hi,mul_add]
  · simp [stretch,step_other hj,hj]

include c in
/-- Norm periodicity for the entire polynomial, not just a primary component. -/
theorem part_isometry (hi : i ∈ A) (hρ : 0 < ρ)
    (hm : ∀ z ∈ logBox A ρ, ∀ v, hodgeNorm (q (step i z)) (T i v) = hodgeNorm (q z) v)
    {z : Cn n} (hz : z ∈ logBox A (min 1 ρ)) (v : B) :
    hodgeNorm (q (stretch A D (step i z))) (polynomialPart hc hu A (stretch A D (step i z)) v) =
      hodgeNorm (q (stretch A D z)) (polynomialPart hc hu A (stretch A D z) v) := by
  obtain ⟨u,rfl⟩ := LinearMap.surjective_of_injective (diagonal_injective hc c
    (logProjection_mem (lt_min one_pos hρ) hz)) v
  let w := stretch A D z
  have iter (l : ℕ) : (step i)^[l] w ∈ logBox A ρ ∧
      hodgeNorm (q ((step i)^[l] w)) (fullGauge hc hu A ((step i)^[l] w) u) =
        hodgeNorm (q w) (fullGauge hc hu A w u) := by
    induction l with
    | zero => exact ⟨stretch_mem c.pos hρ hz,rfl⟩
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨step_mem hi ih.1,by rw [fullGauge_step _ _ hi,hm _ ih.1,ih.2]⟩
  have h := (iter D).2
  unfold w at h
  rw [← stretched_step hi,factor_gauge hc hu c,factor_gauge hc hu c,step_proj hi,
    hodgeNorm_complex,hodgeNorm_complex,phase_step c hi] at h
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (phase_ne c z)) h

include c in
/-- Sampling the whole sum in one window. The size of the window is independent
of all the other coordinates and of the filtration vector. -/
theorem mixed_projection (hi : i ∈ A) (hρ : 0 < ρ) (p : ℤ)
    (horiz : ∀ z ∈ logBox A ρ, HAt q z)
    (hm : ∀ z ∈ logBox A ρ, ∀ v, hodgeNorm (q (step i z)) (T i v) = hodgeNorm (q z) v) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ y ∈ sncBox A (min 1 ρ),
      R₀ ≤ (-Real.log ‖y i‖ - -Real.log (min 1 ρ))/2 → ∀ z : ℂ,
      dist (-Complex.log z) (-Complex.log (y i)) ≤ (-Real.log ‖y i‖ - -Real.log (min 1 ρ))/2 * δ →
      ∀ u : B, let w := stretch A D (logBranch A (Function.update y i z))
               let x := stretch A D (logBranch A y)
               let v := polynomialPart hc hu A x u
               polynomialPart hc hu A w u ∈ (q w).fil p →
               hodgeNorm (q x) v ≤ 3 * hodgeNorm (q x) ((q x).P p v) := by
  obtain ⟨d,hd⟩ := slice_polynomial hc hu hi D
  obtain ⟨a,R₀,ha,hR,h⟩ := polynomial_window M d
  obtain ⟨b,hb,hp⟩ := projection_radius M p
  refine ⟨min a b,R₀,lt_min ha hb,hR,?_⟩
  intro y hy hx z hz u
  let t (w : ℂ) := Function.update (logBranch A y) i w
  have ht (w : ℂ) (h : -Real.log (min 1 ρ) < w.re) : t w ∈ logBox A (min 1 ρ) := by
    intro j; by_cases hj : j = i
    · subst j; simpa [t,logDomain,hi] using h
    · unfold t; rw [Function.update_of_ne hj]; exact logBranch_mem hy j
  have ht' (w : ℂ) : AnalyticAt ℂ t w := by
    apply analyticAt_pi_iff.mpr
    intro j; by_cases hj : j = i
    · subst j; simp only [Function.update_self]; exact analyticAt_id
    · simp only [Function.update_of_ne hj]; exact analyticAt_const
  have he (w : ℂ) : t (w+Unipotent.turn) = step i (t w) := by
    funext j; by_cases hj : j = i
    · subst j; simp [t]
    · simp [t,Function.update_of_ne hj,step_other hj]
  have ht₀ : t (-Complex.log (y i)) = logBranch A y := by
    unfold t
    rw [show -Complex.log (y i) = logBranch A y i by simp [logBranch,hi],Function.update_eq_self]
  have htz : t (-Complex.log z) = logBranch A (Function.update y i z) := by
    funext j; by_cases hj : j = i
    · subst j; simp [t,logBranch,hi]
    · simp [t,logBranch,hj]
  let F := q ∘ stretch A D ∘ t
  let g := fun w ↦ polynomialPart hc hu A (stretch A D (t w)) u
  let x := -Complex.log (y i)
  let R := (x.re - -Real.log (min 1 ρ))/2
  have hx' : R₀ ≤ R := by simpa only [R,x,Complex.neg_re,Complex.log_re] using hx
  have hz' : dist (-Complex.log z) x ≤ R * min a b := by
    simpa only [R,x,Complex.neg_re,Complex.log_re] using hz
  have hr := hR.trans_le hx'
  have hf (w : ℂ) (hw : -Real.log (min 1 ρ) < w.re) : HAt F w := by
    have hcomp : HAt (q ∘ stretch A D) (t w) :=
      (horiz _ (stretch_mem c.pos hρ (ht w hw))).comp (stretch_analytic A D (t w))
    exact hcomp.comp (ht' w)
  have hF (w : ℂ) (hw : dist w x ≤ R) : HAt F w := by
    apply hf; rw [dist_eq_norm] at hw
    have hh := (neg_le_abs (w-x).re).trans ((Complex.abs_re_le_norm _).trans hw)
    rw [Complex.sub_re] at hh; unfold R at *; linarith only [hh,hr]
  obtain ⟨v,hv⟩ := hd (logBranch A y) u
  have hstep (w : ℂ) (hw : -Real.log (min 1 ρ) < w.re) :
      hodgeNorm (F (w + Unipotent.turn)) (g (w + Unipotent.turn)) = hodgeNorm (F w) (g w) := by
    simp only [F,g,Function.comp_apply,he]
    exact part_isometry hc hu c hi hρ hm (ht w hw) u
  have hpol := h _ F hf g v hv hstep x hx' (-Complex.log z)
    (hz'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le))
  have hpr := hp F x R hF (-Complex.log z)
    (hz'.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le))
  simp only [F,g,x,Function.comp_apply,ht₀,htz] at hpol hpr
  exact fun hmem ↦ coercive hpr hpol hmem
end Window
section Orthogonality
variable {M : Model B}

omit [FiniteDimensional ℂ B] in
/-- Orthogonality is for the polarization. No positive-definiteness or
semisimplicity of the monodromy is used here. -/
private theorem primary_orthogonal {U : Module.End ℂ B} {x y : ℂ}
    (iso : ∀ v w, M.h (U v) (U w) = M.h v w)
    (hx : ‖x‖ = 1) (hxy : x ≠ y) {v w : B}
    (hv : v ∈ U.maxGenEigenspace x) (hw : w ∈ U.maxGenEigenspace y) : M.h v w = 0 := by
  have hne : (starRingEnd ℂ) x * y ≠ 1 := by
    intro he
    have hm := congrArg (fun z : ℂ ↦ x * z) he
    rw [← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hx] at hm
    exact hxy (by simpa using hm.symm)
  obtain ⟨l,hl⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hw
  clear hv hw
  induction l generalizing v w k with
  | zero => simp only [pow_zero,Module.End.one_apply] at hl; simp [hl]
  | succ l ih =>
    induction k generalizing w with
    | zero => simp only [pow_zero,Module.End.one_apply] at hk; simp [hk]
    | succ k jh =>
      let a := (U - x • 1) v
      let b := (U - y • 1) w
      rw [pow_succ,Module.End.mul_apply] at hk
      have ha : ((U - x • 1) ^ l) a = 0 := by rwa [pow_succ,Module.End.mul_apply] at hl
      have hb : ((U - y • 1) ^ k) b = 0 := hk
      have h₁ : M.h a b = 0 := ih ha k hb
      have h₂ : M.h a w = 0 := ih ha (k+1) (by rw [pow_succ,Module.End.mul_apply]; exact hk :
        ((U - y • 1) ^ (k+1)) w = 0)
      have h₃ : M.h v b = 0 := jh hb
      have hv : U v = a + x • v := (sub_add_cancel (U v) (x • v)).symm
      have hw : U w = b + y • w := (sub_add_cancel (U w) (y • w)).symm
      have e := iso v w
      rw [hv,hw,map_add M.h,map_smulₛₗ M.h,LinearMap.add_apply,LinearMap.smul_apply,
        map_add,map_add,map_smul,map_smul,h₁,h₂,h₃] at e
      simp only [smul_eq_mul,mul_zero,zero_add,← mul_assoc] at e
      exact (mul_eq_zero.mp (show ((starRingEnd ℂ) x * y - 1) * M.h v w = 0 by
        rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr hne)

include hu in
private theorem component_pair (iso : ∀ j v w, M.h (T j v) (T j w) = M.h v w)
    (χ : Character T) (v w : B) :
    M.h (component hc χ v : B) w = M.h v (component hc χ w : B) := by
  have orth (ψ ξ : Character T) (hne : ψ ≠ ξ) :
      M.h (component hc ψ v : B) (component hc ξ w : B) = 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show ψ.val ≠ ξ.val from fun he ↦ hne (Subtype.ext he))
    exact primary_orthogonal (iso j) (hu ψ j) hj
      (block_le ψ j (component hc ψ v).property) (block_le ξ j (component hc ξ w).property)
  conv_lhs => arg 2; rw [← sum_components hc w]
  conv_rhs => arg 1; arg 2; rw [← sum_components hc v]
  rw [map_sum,map_sum,LinearMap.sum_apply,Finset.sum_eq_single_of_mem χ (Finset.mem_univ _)
    (fun ψ _ hψ ↦ orth χ ψ hψ.symm),Finset.sum_eq_single_of_mem χ (Finset.mem_univ _)
    (fun ψ _ hψ ↦ orth ψ χ hψ)]

include hu in
theorem component_projection (iso : ∀ j v w, M.h (T j v) (T j w) = M.h v w)
    (Q : Flag M) (p : ℤ) (χ : Character T)
    (hs : ∀ u ∈ Q.fil p, (component hc χ u : B) ∈ Q.fil p) (v : B) :
    Q.P p (component hc χ v : B) = (component hc χ (Q.P p v) : B) := by
  apply sub_eq_zero.mp
  apply M.nondeg
  intro w
  have h := component_pair hc hu iso χ
  have e : M.h w (component hc χ (Q.P p v) : B) = M.h (Q.P p w) (component hc χ (Q.P p v) : B) := by
    rw [Q.P_symm,Q.P_eq (hs _ (Q.P_mem p v))]
  rw [map_sub,← Q.P_symm,e,← h,← h,Q.h_P _ (hs _ (Q.P_mem p w)),sub_self]
end Orthogonality

end Higgs.Plucker.RankMixed

open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
open Higgs.Plucker.Transverse Higgs.Plucker.RankDisk Higgs.Plucker.RankCross Higgs.Plucker.BaseGauge
namespace BoxMarking
variable {r h a} {n : ℕ} {i : Fin n} {axes : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
    (m : r.BoxMarking h a φ axes ρ s)
open Higgs.Plucker.RankMixed
variable {D : ℕ} (c : Grid m.transition axes D)

/-- Change the branch in the *actual* marked filtration before cancelling the
common scalar. No assumption of equivariance of the step is needed. -/
theorem upstairs_mem (p : ℤ) {y : Cn n} (hy : y ∈ sncBox axes (min 1 ρ)) {u : Cn k}
    (hu : u ∈ upstairs m.commute c (m.gauged p) y) :
    let z := stretch axes D (logBranch axes y)
    polynomialPart m.commute m.character_unit axes z u ∈ (m.q z).fil p := by
  let z := stretch axes D (logBranch axes y)
  have hz : z ∈ logBox axes ρ := stretch_mem c.pos (m.hs.trans m.hsρ) (logBranch_mem hy)
  have he : logProjection axes z = RankMixed.cover axes D y := by
    unfold z; rw [project_stretch,logProjection_branch hy]
  have ht := cover_mem c.pos hy
  obtain ⟨v,hv,rfl⟩ := hu
  have hb := logBranch_mem ht
  have he' : r.v (m.σ (logBranch axes (RankMixed.cover axes D y))) = r.v (m.σ z) := by
    rw [m.proj _ hb,m.proj _ hz,logProjection_branch ht,he]
  have hf := m.generalFrame_down hz
  rw [he] at hf
  have hv' := (m.mem_gauged p v).mp hv
  rw [m.fil _ hb] at hv'
  have hu' : fullGauge m.commute m.character_unit axes z v ∈ (m.q z).fil p := by
    rw [m.fil _ hz]
    exact (r.marked_step_iff_of_coord h a he' (DFunLike.congr_fun hf v) p).mp hv'
  unfold z at hu'
  rw [factor_gauge _ _ c,logProjection_branch hy] at hu'
  exact (Submodule.smul_mem_iff _ (phase_ne c _)).mp hu'

/-- Actual annular lifts of the modified family; the projection at the centre
is taken only once, on the whole fibre. -/
theorem mixed_annular (p : ℤ) : AnnularLifts axes (upstairs m.commute c (m.gauged p)) := by
  have hρ := m.hs.trans m.hsρ
  let R := min 1 ρ
  have hR : 0 < R := lt_min one_pos hρ
  let Q := m.q ∘ stretch axes D
  have hQ (z : Cn n) (hz : z ∈ logBox axes R) : HAt Q z :=
    (m.horiz _ (stretch_mem c.pos hρ hz)).comp (stretch_analytic axes D z)
  obtain ⟨C,l,hC,hbound⟩ := hodge_logs hQ (half_pos hR) (half_lt_self hR)
    (moderate_stretch m.commute m.character_unit axes D R)
  refine RankCross.annular hR (fun y hy ↦ upstairs_columns m.commute c hy
    (m.hasColumns_fullGauge p (cover_mem c.pos hy))) ?_
  intro i hi
  obtain ⟨δ,R₀,hδ,_,hproj⟩ := mixed_projection m.commute m.character_unit c hi hρ p m.horiz
    (fun _ hz ↦ m.transition_isometry hi hz)
  refine ⟨δ,R₀,C,l,hδ,hC,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with y hy hb hx
  let A := Q (logBranch axes y)
  let g := polynomialPart m.commute m.character_unit axes (stretch axes D (logBranch axes y))
  have hr : finrank ℂ (A.fil p) = m.rankAtCenter p := by
    let z := stretch axes D (logBranch axes y)
    have hz : z ∈ logBox axes ρ := stretch_mem c.pos hρ (logBranch_mem hb)
    have ht := logProjection_mem hρ hz
    let w := logBranch axes (logProjection axes z)
    have hw : w ∈ logBox axes ρ := logBranch_mem ht
    have he : r.v (m.σ w) = r.v (m.σ z) := by
      unfold w; rw [m.proj _ hw,m.proj _ hz,logProjection_branch ht]
    let e := (r.markingToFibre a (m.σ w)).trans (r.markingToFibre a (m.σ z)).symm
    have hmap : ((m.q w).fil p).map e.toLinearMap = A.fil p := by
      ext v
      obtain ⟨u,rfl⟩ := e.surjective v
      have hmem : e u ∈ ((m.q w).fil p).map e.toLinearMap ↔ u ∈ (m.q w).fil p := by
        constructor
        · rintro ⟨v,hv,heq⟩; exact e.injective heq ▸ hv
        · exact fun hu ↦ ⟨u,hu,rfl⟩
      rw [hmem]
      change u ∈ (m.q w).fil p ↔ e u ∈ (m.q z).fil p
      rw [m.fil _ hw,m.fil _ hz]
      exact r.marked_step_iff_of_coord h a he
        ((r.markingToFibre a (m.σ z)).apply_symm_apply (r.markingToFibre a (m.σ w) u)).symm p
    rw [← hmap,← (e.submoduleMap ((m.q w).fil p)).finrank_eq]
    exact m.rank_eq ht p
  let e := (finBasisOfFinrankEq ℂ (A.fil p) hr).equivFun
  let P := (A.P p).toLinearMap.codRestrict (A.fil p) (A.P_mem p)
  refine ⟨e.toLinearMap.comp (P.comp g.toLinearMap),?_⟩
  intro z hz hd u hu v he
  have hp : A.P p (g u) = A.P p (g v) := congrArg Subtype.val
    (e.injective (show e (P (g u)) = e (P (g v)) from he))
  let K := C * logs axes y ^ l
  have hk : 0 ≤ K := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) _)
  have ha : hodgeNorm A (g u) ≤ 3 * hodgeNorm A (A.P p (g u)) :=
    hproj y hb hx z hd u (m.upstairs_mem c p hz hu)
  rw [hp] at ha
  calc
    ‖u‖ ≤ K * hodgeNorm A (g u) := (hy u).2
    _ ≤ K * (3 * (K * ‖v‖)) := mul_le_mul_of_nonneg_left (ha.trans
      (mul_le_mul_of_nonneg_left ((contract A p _).trans (hy v).1) (by norm_num))) hk
    _ = 3 * K^2 * ‖v‖ := by ring

/-- Exact limiting rank on the cover, before descent. -/
theorem mixed_upstairs_limit (p : ℤ) :
    finrank ℂ (limitSpan (𝓝[sncBox axes (min 1 ρ)] (0 : Cn n)) (upstairs m.commute c (m.gauged p))) =
      m.rankAtCenter p := by
  have hR := lt_min one_pos (m.hs.trans m.hsρ)
  rw [snc_nhds_eq_regular _ hR]
  refine finrank_limitSpan_of_minimum ?_ ?_ (m.mixed_annular c p).minimum
  · rw [← snc_nhds_eq_regular _ hR]
    filter_upwards [self_mem_nhdsWithin] with t ht using
      upstairs_columns m.commute c ht (m.hasColumns_fullGauge p (cover_mem c.pos ht))
  · rw [← snc_nhds_eq_regular _ hR]
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Submodule.finrank_map_le _ _).trans_eq (m.gauged_rank p (cover_mem c.pos ht))

include c in
/-- No step is assumed to be stable under any spectral projection. -/
theorem mixed_limit (p : ℤ) :
    finrank ℂ (limitSpan (𝓝[sncBox axes ρ] (0 : Cn n)) (m.gauged p)) = m.rankAtCenter p :=
  descend_limit m.commute c (m.hs.trans m.hsρ) (fun _ ht ↦ m.hasColumns_fullGauge p ht)
    (m.mixed_upstairs_limit c p).le

/-- Projectively quasi-unipotent monodromy: no assumed splitting of the step. -/
theorem mixed_limit_of_equal_powers (p : ℤ) (hD : 0 < D)
    (hp : ∀ χ ψ : Character m.transition, ∀ i ∈ axes, χ.val i ^ D = ψ.val i ^ D) :
    finrank ℂ (limitSpan (𝓝[sncBox axes ρ] (0 : Cn n)) (m.gauged p)) = m.rankAtCenter p := by
  obtain ⟨c⟩ := grid_of_equal_powers m.character_unit hD hp
  exact m.mixed_limit c p

section SplitStep
attribute [local instance] charsFintype
open private overlap_coord log_pair from HiggsGeneralGlue

private theorem transition_pairing (i : Fin n) (v w : Cn k) :
    (r.markedModel h a m.u).h (m.transition i v) (m.transition i w) =
      (r.markedModel h a m.u).h v w := by
  by_cases hi : i ∈ axes
  · let z := logCenter axes s
    have hz : z ∈ logBox axes ρ := logCenter_mem axes m.hs m.hsρ
    have hz' := step_mem hi hz
    have h₁ := m.proj z hz
    have h₂ := (m.proj _ hz').trans (congrArg φ (step_proj hi z))
    have hm := r.frameChange_matches h ⟨_,h₁⟩ ⟨_,h₂⟩
    rw [← m.transition_eq hi hz,LinearEquiv.coe_coe,r.markedModel_form,r.markedModel_form,
      overlap_coord r a _ _ h₁ h₂]
    conv_lhs => rw [log_pair m hz']
    conv_rhs => rw [log_pair m hz]
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact hm.pair (a v) (a w)
  · simp [transition,hi]

/-- Only this single step on the principal sheet is tested. Neither its
neighbours nor the nilpotent parts have to preserve the splitting of the flag. -/
def SplitStep (p : ℤ) : Prop :=
  ∀ t ∈ sncBox axes ρ, ∀ χ : Character m.transition, ∀ v ∈ (m.q (logBranch axes t)).fil p,
    (component m.commute χ v : Cn k) ∈ (m.q (logBranch axes t)).fil p

theorem SplitStep.gauged_component {m : r.BoxMarking h a φ axes ρ s} {p : ℤ}
    (hs : m.SplitStep p) {t : Cn n} (ht : t ∈ sncBox axes ρ)
    (χ : Character m.transition) {v : Cn k} (hv : v ∈ m.gauged p t) :
    (component m.commute χ v : Cn k) ∈ m.gauged p t := by
  rw [m.mem_gauged,fullGauge_block]
  have h' := hs t ht χ _ ((m.mem_gauged p v).mp hv)
  rw [component_gauge] at h'
  exact h'

/-- All component estimates use the *same* readout of dimension `rankAtCenter p`.
The polarization makes this readout commute with the splitting; the norm used
to sum the resulting estimates need not make different blocks orthogonal. -/
theorem split_annular (p : ℤ) (hs : m.SplitStep p) : AnnularLifts axes (m.gauged p) := by
  have hρ := m.hs.trans m.hsρ
  obtain ⟨C,l,hC,hbound⟩ := hodge_logs m.horiz m.hs m.hsρ
    (moderate_logPart m.commute m.character_unit axes ρ)
  let J := ∑ χ : Character m.transition, ‖component m.commute χ‖
  have hJ : 0 ≤ J := Finset.sum_nonneg fun χ _ ↦ norm_nonneg (component m.commute χ)
  refine RankCross.annular hρ (fun _ ht ↦ m.hasColumns_fullGauge p ht) ?_
  intro i hi
  choose δ R hδ hR hproj using fun χ ↦ m.cross_block_projection hi p χ
  have hd : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ χ, d ≤ δ χ := eventually_all.mpr fun χ ↦
    (eventually_lt_nhds (hδ χ)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h ↦ h.le
  obtain ⟨d,hd₀,hd⟩ := (Eventually.and (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from
    self_mem_nhdsWithin) hd).exists
  obtain ⟨r₀,hr⟩ := Finite.bddAbove_range R
  refine ⟨d,r₀,(J+1)*C,l,hd₀,by positivity,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with y hy hb hx
  let Q := m.q (logBranch axes y)
  let g := logPart m.commute m.character_unit axes y
  let e := (finBasisOfFinrankEq ℂ (Q.fil p) (m.rank_eq hb p)).equivFun
  let P := (Q.P p).toLinearMap.codRestrict (Q.fil p) (Q.P_mem p)
  refine ⟨e.toLinearMap.comp (P.comp g.toLinearMap),?_⟩
  intro z hz hw u hu v he
  have hp : Q.P p (g u) = Q.P p (g v) := congrArg Subtype.val
    (e.injective (show e (P (g u)) = e (P (g v)) from he))
  let K := C * logs axes y ^ l
  have hk : 0 ≤ K := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) _)
  have hpart (χ : Character m.transition) :
      ‖(component m.commute χ u : Cn k)‖ ≤ 3*K^2 * (‖component m.commute χ‖ * ‖v‖) := by
    have hx' := (hr (Set.mem_range_self χ)).trans hx
    have hw' := hw.trans (mul_le_mul_of_nonneg_left (hd χ) ((hR χ).trans_le hx').le)
    let w := component m.commute χ u
    let x := component m.commute χ v
    have hh (b : Cn k) : Q.P p (g (component m.commute χ b : Cn k)) =
        (component m.commute χ (Q.P p (g b)) : Cn k) := by
      rw [← component_projection m.commute m.character_unit m.transition_pairing Q p χ (hs y hb χ)]
      unfold g; rw [logPart_joint,component_logPart]
    have ha : hodgeNorm Q (g w.val) ≤ 3 * hodgeNorm Q (Q.P p (g w.val)) :=
      hproj χ y hb hx' z hw' _ (hs.gauged_component hz χ hu) w.property
    rw [show Q.P p (g w.val) = Q.P p (g x.val) by unfold w x; rw [hh,hh,hp]] at ha
    calc
      ‖w.val‖ ≤ K * hodgeNorm Q (g w.val) := (hy _).2
      _ ≤ K * (3 * (K * ‖x.val‖)) := mul_le_mul_of_nonneg_left (ha.trans
        (mul_le_mul_of_nonneg_left ((contract Q p _).trans (hy _).1) (by norm_num))) hk
      _ = 3 * K^2 * ‖x‖ := by rw [Submodule.norm_coe]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((component m.commute χ).le_opNorm v) (by positivity)
  calc
    ‖u‖ ≤ ∑ χ : Character m.transition, ‖(component m.commute χ u : Cn k)‖ :=
      (congrArg norm (sum_components m.commute u).symm).le.trans (norm_sum_le _ _)
    _ ≤ 3*K^2 * (J * ‖v‖) := by
      unfold J; rw [Finset.sum_mul,Finset.mul_sum]; exact Finset.sum_le_sum fun χ _ ↦ hpart χ
    _ ≤ _ := by
      rw [mul_assoc (J+1),mul_pow (J+1)]
      change 3 * K^2 * (J * ‖v‖) ≤ 3 * ((J+1)^2 * K^2) * ‖v‖
      have hle : J ≤ (J+1)^2 := by nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle
        (norm_nonneg v)) (by positivity)) (by apply le_of_eq; ring)

/-- Exact rank for arbitrary unitary spectrum, without any common denominator,
when the tested step splits under the joint primary projections. -/
theorem split_limit (p : ℤ) (hs : m.SplitStep p) :
    finrank ℂ (limitSpan (𝓝[sncBox axes ρ] (0 : Cn n)) (m.gauged p)) = m.rankAtCenter p := by
  have hρ := m.hs.trans m.hsρ
  rw [snc_nhds_eq_regular _ hρ]
  refine finrank_limitSpan_of_minimum ?_ ?_ (m.split_annular p hs).minimum
  · rw [← snc_nhds_eq_regular _ hρ]
    filter_upwards [self_mem_nhdsWithin] with t ht using m.hasColumns_fullGauge p ht
  · rw [← snc_nhds_eq_regular _ hρ]
    filter_upwards [self_mem_nhdsWithin] with t ht using (m.gauged_rank p ht).le
end SplitStep
end BoxMarking

open LocalFrames
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

open Higgs.Plucker.RankMixed
omit [IsOpenImmersion j.hom] in
/-- Arbitrarily many split axes and joint blocks, with no condition on the
filtration. The common offset on each axis need not be rational. -/
theorem rankBound_mixed_grid (p : ℤ) {d : ℕ}
    (c : Grid I.m.transition (normalAxes I.n I.C.dim) d) : I.RankBound p :=
  (I.m.mixed_limit c p).le

omit [IsOpenImmersion j.hom] in
/-- Equal powers of eigenvalues, not equality of the monodromy operators. -/
theorem rankBound_mixed_powers (p : ℤ) {d : ℕ} (hd : 0 < d)
    (hp : ∀ χ ψ : Character I.m.transition, ∀ i ∈ normalAxes I.n I.C.dim,
      χ.val i ^ d = ψ.val i ^ d) : I.RankBound p :=
  (I.m.mixed_limit_of_equal_powers p hd hp).le

omit [IsOpenImmersion j.hom] in
/-- No arithmetic condition on the eigenvalues, only the joint projections of
this one step on the principal sheet. -/
theorem rankBound_mixed_split (p : ℤ) (hs : I.m.SplitStep p) : I.RankBound p :=
  (I.m.split_limit p hs).le
end GeneralChart
end SelectedFrame.Restriction

#print axioms Higgs.Plucker.RankMixed.component_projection
#print axioms SelectedFrame.Restriction.BoxMarking.split_annular
#print axioms SelectedFrame.Restriction.BoxMarking.split_limit
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_mixed_split
#print axioms Higgs.Plucker.RankMixed.grid_of_equal_powers
#print axioms Higgs.Plucker.RankMixed.slice_polynomial
#print axioms Higgs.Plucker.RankMixed.moderate_stretch
#print axioms Higgs.Plucker.RankMixed.descend_limit
#print axioms Higgs.Plucker.RankMixed.part_isometry
#print axioms Higgs.Plucker.RankMixed.mixed_projection
#print axioms SelectedFrame.Restriction.BoxMarking.upstairs_mem
#print axioms SelectedFrame.Restriction.BoxMarking.mixed_annular
#print axioms SelectedFrame.Restriction.BoxMarking.mixed_upstairs_limit
#print axioms SelectedFrame.Restriction.BoxMarking.mixed_limit
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_mixed_grid
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_mixed_powers
end Positive.Active
