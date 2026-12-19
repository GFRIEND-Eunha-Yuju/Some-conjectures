import DengRawPatch
import HiggsUnipotentSNC
import DengWeightSplit
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # §4.3. Joint weights and the SNC frame without an arithmetic hypothesis

We use the convention `tᵢ = exp (-zᵢ)` of `HiggsUnipotentSNC`. A positive
circuit translates `zᵢ` by `-2πi`. We first split the actual commuting
operators, not a tuple of powers of them. No roots of unity are needed.
-/
noncomputable section
open Filter Topology Metric Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped Classical TensorProduct
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc
namespace Higgs.Plucker.GeneralSNC
open Unipotent
variable {n : ℕ} {A : Finset (Fin n)} {ρ s : ℝ} {z t : Cn n}

section Algebra
variable {B : Type} [AddCommGroup B] [Module ℂ B]

def joint (T : Fin n → Module.End ℂ B) (χ : Fin n → ℂ) : Submodule ℂ B :=
  ⨅ i, (T i).maxGenEigenspace (χ i)

/-- Only simultaneous characters which actually occur. -/
abbrev Character (T : Fin n → Module.End ℂ B) := {χ : Fin n → ℂ // joint T χ ≠ ⊥}

def block (T : Fin n → Module.End ℂ B) (χ : Character T) : Submodule ℂ B := joint T χ.val

variable {T : Fin n → Module.End ℂ B} (hc : ∀ i j, Commute (T i) (T j)) (χ : Character T)

theorem block_le (i : Fin n) : block T χ ≤ (T i).maxGenEigenspace (χ.val i) :=
  iInf_le (fun j ↦ (T j).maxGenEigenspace (χ.val j)) i

variable [FiniteDimensional ℂ B]

theorem eigenvalue (i : Fin n) : (T i).HasEigenvalue (χ.val i) := by
  apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := finrank ℂ B)
  rw [Module.End.hasGenEigenvalue_iff, ← Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
  exact fun he ↦ χ.property (eq_bot_iff.mpr ((block_le χ i).trans he.le))

instance charactersFinite (T : Fin n → Module.End ℂ B) : Finite (Character T) := by
  have hf := Set.Finite.pi (fun i ↦ (T i).finite_hasEigenvalue)
  have h : {x | joint T x ≠ ⊥}.Finite := hf.subset (fun x hx i _ ↦ eigenvalue (T := T) ⟨x,hx⟩ i)
  exact h.to_subtype

include hc in
theorem splitting : DirectSum.IsInternal (block T) := by
  have hm := fun i j (x : ℂ) ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) x
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hind : iSupIndep (joint T) := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T hm
  refine ⟨hind.comp (Subtype.val_injective (p := fun x ↦ joint T x ≠ ⊥)),top_unique ?_⟩
  have hs : iSup (joint T) = ⊤ := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo
    T hm (fun i ↦ (T i).iSup_maxGenEigenspace_eq_top)
  rw [← hs]
  apply iSup_le
  intro x
  by_cases hx : joint T x = ⊥
  · rw [hx]; exact bot_le
  · exact le_iSup (block T) ⟨x,hx⟩

/-- In particular this works before choosing any norm on the complexified real fibre. -/
theorem real_splitting {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (R : Fin n → Module.End ℝ H) (hR : ∀ i j, Commute (R i) (R j)) :
    DirectSum.IsInternal (block (fun i ↦ (R i).baseChange ℂ)) := by
  apply splitting
  intro i j
  change (R i).baseChange ℂ * (R j).baseChange ℂ = (R j).baseChange ℂ * (R i).baseChange ℂ
  rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, (hR i j).eq]

omit [FiniteDimensional ℂ B] in
theorem stable (hc : ∀ i j, Commute (T i) (T j)) (χ : Character T) (i : Fin n) :
    ∀ x ∈ block T χ, T i x ∈ block T χ := by
  intro x hx
  simp only [block,joint,Submodule.mem_iInf]
  exact fun j ↦ Module.End.mapsTo_maxGenEigenspace_of_comm
    (hc j i) (χ.val j) (block_le χ j hx)

def restricted (hc : ∀ i j, Commute (T i) (T j)) (χ : Character T) (i : Fin n) :
    Module.End ℂ (block T χ) := (T i).restrict (stable hc χ i)

def unip (hc : ∀ i j, Commute (T i) (T j)) (χ : Character T) (i : Fin n) :
    Module.End ℂ (block T χ) := (χ.val i)⁻¹ • restricted hc χ i

omit [FiniteDimensional ℂ B] in
theorem unip_commute (i j : Fin n) : Commute (unip hc χ i) (unip hc χ j) := by
  have h : Commute (restricted hc χ i) (restricted hc χ j) := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun (hc i j).eq v.val)
  exact (h.smul_left _).smul_right _

theorem unip_nil (i : Fin n) (h0 : χ.val i ≠ 0) : IsNilpotent (unip hc χ i - 1) := by
  let D := restricted hc χ i - χ.val i • (1 : Module.End ℂ (block T χ))
  let E := T i - χ.val i • (1 : Module.End ℂ B)
  have hpow (k : ℕ) (v : block T χ) : ((D ^ k) v : B) = (E ^ k) v.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
      exact congrArg E ih
  have hd : IsNilpotent D := by
    refine ⟨finrank ℂ B,LinearMap.ext fun v ↦ Subtype.ext ?_⟩
    rw [hpow]
    have hv := block_le χ i v.property
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,Module.End.mem_genEigenspace_nat,
      LinearMap.mem_ker] at hv
    exact hv
  simpa only [D,smul_sub,inv_smul_smul₀ h0,unip] using hd.smul (χ.val i)⁻¹

end Algebra

section InverseFamily
variable {H B : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup B] [Module ℂ B]

/-- Return from the coordinate action to the original real operators. In particular
we invert the characters, not the nilpotence hypothesis of a power. -/
theorem based_real_family (R : Fin n → H ≃ₗ[ℝ] H) (T : Fin n → Module.End ℂ B)
    (e : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] H)) (hc : ∀ i j, Commute (T i) (T j))
    (hu : ∀ i u, (T i).HasEigenvalue u → ‖u‖ = 1)
    (he : ∀ i v, LinearEquiv.baseChange ℝ ℂ H H (R i) (e (T i v)) = e v) :
    (∀ i j, Commute (R i) (R j)) ∧
    DirectSum.IsInternal (block (fun i ↦ (R i).toLinearMap.baseChange ℂ)) ∧
    ∀ i u, Module.End.HasEigenvalue ((R i).toLinearMap.baseChange ℂ) u → ‖u‖ = 1 := by
  let L := fun i ↦ LinearEquiv.baseChange ℝ ℂ H H (R i)
  have hh (i : Fin n) (v : B) : (L i).symm (e v) = e (T i v) :=
    (LinearEquiv.symm_apply_eq _).mpr (he i v).symm
  have cc (i j : Fin n) : Commute (L i) (L j) := by
    apply Commute.inv_left_iff.mp
    apply Commute.inv_right_iff.mp
    apply LinearEquiv.ext
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    change (L i).symm ((L j).symm (e w)) = (L j).symm ((L i).symm (e w))
    rw [hh,hh,hh,hh]
    exact congrArg e (DFunLike.congr_fun (hc i j).eq w)
  have cr (i j : Fin n) : Commute (R i) (R j) := by
    apply LinearEquiv.ext
    intro x
    have h := DFunLike.congr_fun (cc i j).eq ((1 : ℂ) ⊗ₜ[ℝ] x)
    change L i (L j ((1 : ℂ) ⊗ₜ[ℝ] x)) = L j (L i ((1 : ℂ) ⊗ₜ[ℝ] x)) at h
    simp only [L,LinearEquiv.baseChange_tmul] at h
    simpa using congrArg (fun t : ℂ ⊗[ℝ] H ↦ TensorProduct.lid ℝ H
        (TensorProduct.map Complex.reLm LinearMap.id t)) h
  refine ⟨cr,real_splitting (fun i ↦ (R i).toLinearMap) (fun i j ↦
    LinearMap.ext fun v ↦ DFunLike.congr_fun (cr i j).eq v),?_⟩
  intro i u h
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  have hv' : L i v = u • v := hv.apply_eq_smul
  have h0 : u ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hv'
    exact ((L i).map_ne_zero_iff.mpr hv.2) hv'
  have ht : (T i).HasEigenvalue u⁻¹ := by
    rw [Module.End.hasEigenvalue_iff]
    intro hz
    have hx : e.symm v ∈ (T i).eigenspace u⁻¹ := by
      rw [Module.End.mem_eigenspace_iff]
      apply e.injective
      rw [← hh,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_eq,map_smul,
        hv',inv_smul_smul₀ h0]
    rw [hz,Submodule.mem_bot] at hx
    exact (e.symm.map_ne_zero_iff.mpr hv.2) hx
  simpa only [norm_inv,inv_eq_one] using hu i _ ht
end InverseFamily

/-! ### Why the actual eigenvalues have modulus one

A long vertical displacement need not be small at a fixed basepoint. For
*each* number of turns take the basepoint further to the right: all turns
then fit in a single Schwarz estimate, with the very same constant 2.
-/
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {M : Model B}

theorem hodgeNorm_complex (p : Flag M) (u : ℂ) (v : B) :
    hodgeNorm p (u • v) = ‖u‖ * hodgeNorm p v := by
  obtain ⟨e,he⟩ := exists_hodge_coordinates p rfl
  rw [← he,← he,map_smul,norm_smul]

private theorem pow_squeeze {a : ℝ}
    (h : ∀ k : ℕ, a ^ k ≤ 2 ∧ 1 ≤ 2 * a ^ k) : a = 1 := by
  have hp : 0 < a := by have hh := (h 1).2; rw [pow_one] at hh; linarith
  apply le_antisymm
  · by_contra! he
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt 2 he
    exact (h k).1.not_gt hk
  · by_contra! he
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt 2 (one_lt_inv₀ hp |>.mpr he)
    rw [inv_pow,← one_div] at hk
    exact (h k).2.not_gt ((lt_div_iff₀ (pow_pos hp k)).mp hk)

theorem horizontal_spectrum {c : ℝ} {F : ℂ → Flag M} (hf : ∀ w : ℂ, c < w.re → HAt F w)
    {U : Module.End ℂ B} (hm : ∀ w : ℂ, c < w.re → ∀ v,
      hodgeNorm (F (w + Unipotent.turn)) (U v) = hodgeNorm (F w) v)
    {u : ℂ} (hu : U.HasEigenvalue u) : ‖u‖ = 1 := by
  obtain ⟨v,hv⟩ := hu.exists_hasEigenvector
  have hp (w : ℂ) := hodgeSq_pos (F w) hv.2
  let a := ‖u‖ ^ 2
  have he (w : ℂ) (hw : c < w.re) : a * hodgeSq (F (w + Unipotent.turn)) v = hodgeSq (F w) v := by
    have e := hm w hw v
    rw [hv.apply_eq_smul,hodgeNorm_complex] at e
    rw [← hodgeNorm_sq,← hodgeNorm_sq,show a = ‖u‖ ^ 2 from rfl,← mul_pow,e]
  let d (k : ℕ) := (k : ℂ) * Unipotent.turn
  have hd (k : ℕ) : (d k).re = 0 := by simp [d]
  have iter (x : ℂ) (hx : c < x.re) (k : ℕ) :
      a ^ k * hodgeSq (F (x + d k)) v = hodgeSq (F x) v := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      rw [show d (k+1) = d k + Unipotent.turn by simp [d,add_mul],← add_assoc,
        pow_succ,mul_assoc,he (x + d k) (by simpa only [Complex.add_re,hd,add_zero] using hx),ih]
  obtain ⟨δ,hδ,hs⟩ := uniform_hodge_radius M
  have ha : a = 1 := by
    apply pow_squeeze
    intro k
    let R := ‖d k‖ / δ
    let x : ℂ := ↑(c + R + 1)
    have hR : 0 ≤ R := div_nonneg (norm_nonneg _) hδ.le
    have hx : c < x.re := by simp only [x,Complex.ofReal_re]; linarith
    have hb (w : ℂ) (hw : dist w x ≤ R) : HAt F w := by
      apply hf
      rw [dist_eq_norm] at hw
      have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans hw)).1
      simp only [Complex.sub_re,x,Complex.ofReal_re] at hl
      linarith
    have hy : dist (x + d k) x ≤ R * δ := by
      rw [dist_eq_norm,add_sub_cancel_left,show R * δ = ‖d k‖ from div_mul_cancel₀ _ hδ.ne']
    obtain ⟨h₁,h₂⟩ := hs F x R hb _ hy v
    rw [← iter x hx k] at h₁ h₂
    constructor
    · exact le_of_mul_le_mul_right h₂ (hp _)
    · rw [← mul_assoc] at h₁
      exact le_of_mul_le_mul_right (by rw [one_mul]; exact h₁) (hp (x + d k))
  unfold a at ha
  nlinarith [norm_nonneg u]

/-! ### Scalar part, including irrational weights -/

def weight (u : ℂ) : ℝ :=
  if u.arg < 0 then u.arg / (2 * Real.pi) + 1 else u.arg / (2 * Real.pi)

theorem weight_range (u : ℂ) : weight u ∈ Set.Ico (0 : ℝ) 1 := by
  have hp := Real.pi_pos
  have h : 0 < 2 * Real.pi := by positivity
  have h₁ : -1 < u.arg / (2 * Real.pi) := (lt_div_iff₀ h).mpr (by linarith [Complex.neg_pi_lt_arg u])
  have h₂ : u.arg / (2 * Real.pi) < 1 := (div_lt_iff₀ h).mpr (by linarith [Complex.arg_le_pi u])
  rw [Set.mem_Ico,weight]
  split_ifs with he
  · have h₃ := div_neg_of_neg_of_pos he h; constructor <;> linarith
  · exact ⟨div_nonneg (le_of_not_gt he) h.le,h₂⟩

theorem weight_turn {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.exp (-(weight u : ℂ) * Unipotent.turn) = u := by
  have h : Complex.exp (↑u.arg * Complex.I) = u := by
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : -(↑(u.arg / (2 * Real.pi)) : ℂ) * Unipotent.turn = ↑u.arg * Complex.I := by
    push_cast
    unfold Unipotent.turn
    field_simp
  unfold weight
  split_ifs
  · rw [Complex.ofReal_add,Complex.ofReal_one,neg_add,add_mul,ha,neg_one_mul,Unipotent.turn,neg_neg,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,h]
  · rw [ha,h]

/-- The scalar on the full cover and the corresponding positive real monomial downstairs. -/
def scalar (A : Finset (Fin n)) (x : Fin n → ℂ) (z : Cn n) : ℂ :=
  ∏ i ∈ A, Complex.exp (-(weight (x i) : ℂ) * z i)

def mass (A : Finset (Fin n)) (x : Fin n → ℂ) (t : Cn n) : ℝ :=
  ∏ i ∈ A, ‖t i‖ ^ weight (x i)

theorem scalar_ne (A : Finset (Fin n)) (x : Fin n → ℂ) (z : Cn n) : scalar A x z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _

theorem scalar_step {x : Fin n → ℂ} {i : Fin n} (hi : i ∈ A) (hx : ‖x i‖ = 1) (z : Cn n) :
    scalar A x (step i z) = x i * scalar A x z := by
  unfold scalar
  rw [← Finset.mul_prod_erase A _ hi,← Finset.mul_prod_erase A (fun j ↦
      Complex.exp (-(weight (x j) : ℂ) * z j)) hi,step_self,mul_add,Complex.exp_add,weight_turn hx]
  rw [mul_comm _ (x i),mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj ↦ by rw [step_other (Finset.mem_erase.mp hj).1]

theorem scalar_norm (x : Fin n → ℂ) (ht : ∀ i ∈ A, t i ≠ 0) :
    ‖scalar A x (logBranch A t)‖ = mass A x t := by
  rw [scalar,norm_prod,mass]
  apply Finset.prod_congr rfl
  intro i hi
  rw [logBranch,ite_eq_left hi,neg_mul_neg,Complex.norm_exp,Complex.re_ofReal_mul,
    Complex.log_re,Real.rpow_def_of_pos (norm_pos_iff.mpr (ht i hi)),mul_comm]

theorem scalar_analytic {g : Cn n → Cn n} (A : Finset (Fin n)) (x : Fin n → ℂ)
    (hg : AnalyticAt ℂ g t) : AnalyticAt ℂ (fun w ↦ scalar A x (g w)) t := by
  unfold scalar
  apply Finset.analyticAt_fun_prod
  intro i _
  exact (analyticAt_const.fun_mul (analyticAt_pi_iff.mp hg i)).cexp

/-! ### Commuting logarithms on the primary blocks -/
variable {T : Fin n → Module.End ℂ B} (hc : ∀ i j, Commute (T i) (T j))
    (hspec : ∀ χ : Character T, ∀ i, ‖χ.val i‖ = 1) (χ : Character T)

omit [FiniteDimensional ℂ B] in
include hspec in
theorem char_ne (i : Fin n) : χ.val i ≠ 0 := norm_pos_iff.mp (by rw [hspec χ i]; exact one_pos)

local instance (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    Algebra ℚ (Module.End ℂ W) := Algebra.compHom _ (algebraMap ℚ ℂ)

omit [FiniteDimensional ℂ B] in
theorem log_commute (i j : Fin n) :
    Commute (monodromyLog (unip hc χ i)) (monodromyLog (unip hc χ j)) :=
  commute_log (commute_log (unip_commute hc χ j i)).symm

def blockGauge (A : Finset (Fin n)) (z : Cn n) : block T χ ≃ₗ[ℂ] block T χ :=
  (gauge A (fun i ↦ unip_nil hc χ i (char_ne hspec χ i)) z).trans
    (LinearEquiv.smulOfUnit (Units.mk0 (scalar A χ.val z) (scalar_ne A χ.val z)))

theorem blockGauge_apply (A : Finset (Fin n)) (z : Cn n) (v : block T χ) :
    blockGauge hc hspec χ A z v = scalar A χ.val z •
      gauge A (fun i ↦ unip_nil hc χ i (char_ne hspec χ i)) z v := rfl

theorem blockGauge_step {i : Fin n} (hi : i ∈ A) (z : Cn n) (v : block T χ) :
    (blockGauge hc hspec χ A (step i z) v : B) = T i (blockGauge hc hspec χ A z v) := by
  rw [blockGauge_apply,blockGauge_apply,gauge_step _ (unip_commute hc χ) hi,
    scalar_step hi (hspec χ i),mul_comm, mul_smul,unip,LinearMap.smul_apply,
    smul_inv_smul₀ (char_ne hspec χ i),Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,map_smul]
  rfl

theorem blockGauge_analytic {g : Cn n → Cn n} {v : Cn n → block T χ}
    (A : Finset (Fin n)) (hg : AnalyticAt ℂ g t) (hv : AnalyticAt ℂ v t) :
    AnalyticAt ℂ (fun w ↦ blockGauge hc hspec χ A (g w) (v w)) t ∧
    AnalyticAt ℂ (fun w ↦ (blockGauge hc hspec χ A (g w)).symm (v w)) t := by
  have ha := scalar_analytic A χ.val hg
  let hu := fun i ↦ unip_nil hc χ i (char_ne hspec χ i)
  exact ⟨ha.fun_smul (gauge_analytic hu A hg hv).1,
    (gauge_analytic hu A hg ((ha.inv (scalar_ne _ _ _)).fun_smul hv)).2⟩

/-! ### Reassemble a single full-rank frame -/
local instance charsFintype (T : Fin n → Module.End ℂ B) : Fintype (Character T) :=
  Fintype.ofFinite _

abbrev Pieces (T : Fin n → Module.End ℂ B) := (χ : Character T) → block T χ

def assemble : Pieces T ≃ₗ[ℂ] B :=
  (DirectSum.linearEquivFunOnFintype ℂ (Character T) (fun χ ↦ ↥(block T χ))).symm.trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (block T)) (splitting hc))

theorem assemble_single (v : block T χ) : assemble hc (Pi.single χ v) = v.val := by
  let f := DirectSum.linearEquivFunOnFintype ℂ (Character T) (fun χ ↦ ↥(block T χ))
  have he : f.symm (Pi.single χ v) = DirectSum.of (fun χ ↦ ↥(block T χ)) χ v := by
    apply f.injective
    rw [LinearEquiv.apply_symm_apply]
    funext ψ
    by_cases e : ψ = χ
    · subst ψ; rw [Pi.single_eq_same]; exact (DirectSum.of_eq_same (β := fun ψ ↦ ↥(block T ψ)) χ v).symm
    · rw [Pi.single_eq_of_ne e]; exact (DirectSum.of_eq_of_ne (β := fun ψ ↦ ↥(block T ψ)) χ ψ v e).symm
  change DirectSum.coeLinearMap (block T) (f.symm _) = _
  rw [he, DirectSum.coeLinearMap_of]

theorem split_single (v : block T χ) : (assemble hc).symm v.val = Pi.single χ v := by
  rw [LinearEquiv.symm_apply_eq,assemble_single]

def fullGauge (A : Finset (Fin n)) (z : Cn n) : B ≃ₗ[ℂ] B :=
  (assemble hc).symm.trans ((LinearEquiv.piCongrRight (fun ψ ↦ blockGauge hc hspec ψ A z)).trans
    (assemble hc))

theorem fullGauge_block (A : Finset (Fin n)) (z : Cn n) (v : block T χ) :
    fullGauge hc hspec A z v.val = (blockGauge hc hspec χ A z v : B) := by
  rw [fullGauge,LinearEquiv.trans_apply,LinearEquiv.trans_apply,split_single,
    ← assemble_single hc χ (blockGauge hc hspec χ A z v)]
  apply congrArg (assemble hc)
  funext ψ
  rw [LinearEquiv.piCongrRight_apply]
  by_cases h : ψ = χ
  · subst ψ; rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

theorem fullGauge_step {i : Fin n} (hi : i ∈ A) (z : Cn n) (v : B) :
    fullGauge hc hspec A (step i z) v = T i (fullGauge hc hspec A z v) := by
  have htop := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp (splitting hc)).2
  have hv : v ∈ ⨆ ψ, block T ψ := by rw [htop]; exact Submodule.mem_top
  refine Submodule.iSup_induction (block T) (motive := fun x ↦
    fullGauge hc hspec A (step i z) x = T i (fullGauge hc hspec A z x)) hv ?_ (by simp) ?_
  · intro ψ x hx
    rw [fullGauge_block hc hspec ψ A (step i z) ⟨x,hx⟩,fullGauge_block hc hspec ψ A z ⟨x,hx⟩]
    exact blockGauge_step hc hspec ψ hi z ⟨x,hx⟩
  · intro x y hx hy; rw [map_add,map_add,map_add,hx,hy]

theorem fullGauge_analytic {g : Cn n → Cn n} {v : Cn n → B} (A : Finset (Fin n))
    (hg : AnalyticAt ℂ g t) (hv : AnalyticAt ℂ v t) :
    AnalyticAt ℂ (fun w ↦ fullGauge hc hspec A (g w) (v w)) t ∧
    AnalyticAt ℂ (fun w ↦ (fullGauge hc hspec A (g w)).symm (v w)) t := by
  let a := assemble hc
  have h₁ : AnalyticAt ℂ (fun w ↦ a.symm (v w)) t :=
    ((LinearMap.toContinuousLinearMap a.symm.toLinearMap).analyticAt _).comp hv
  have h₂ := fun ψ ↦ blockGauge_analytic hc hspec ψ A hg (analyticAt_pi_iff.mp h₁ ψ)
  have ha := (LinearMap.toContinuousLinearMap a.toLinearMap).analyticAt
  simp only [fullGauge,LinearEquiv.symm_trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.symm_symm,LinearEquiv.piCongrRight_symm]
  constructor
  · exact (ha _).comp (analyticAt_pi_iff.mpr (fun ψ ↦ (h₂ ψ).1))
  · exact (ha _).comp (analyticAt_pi_iff.mpr (fun ψ ↦ (h₂ ψ).2))

/-! ### Two-sided bounds without orthogonality of the joint splitting -/

def component : B →L[ℂ] block T χ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj χ).comp (assemble hc).symm.toLinearMap)

theorem component_gauge (A : Finset (Fin n)) (z : Cn n) (v : B) :
    component hc χ (fullGauge hc hspec A z v) = blockGauge hc hspec χ A z (component hc χ v) := by
  change (assemble hc).symm (fullGauge hc hspec A z v) χ = _
  rw [fullGauge,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem sum_components (v : B) : ∑ ψ : Character T, (component hc ψ v : B) = v := by
  let u : Pieces T := (assemble hc).symm v
  have he : ∑ ψ, (Pi.single ψ (u ψ) : Pieces T) = u := by
    funext ψ
    rw [Finset.sum_apply,Finset.sum_pi_single]
    simp
  have h := congrArg (assemble hc) he
  rw [map_sum] at h
  simp only [assemble_single,u,LinearEquiv.apply_symm_apply] at h
  exact h

private theorem log_identity {R : Type} [Ring R] [Algebra ℚ R] : monodromyLog (1 : R) = 0 := by
  rw [monodromyLog,sub_self,Polynomial.aeval_def,PowerSeries.eval₂_trunc_eq_sum_range]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = 0
  · subst i; simp
  · rw [zero_pow hi,mul_zero]

include hspec in
/-- A nontrivial meridian can be detected on a primary block by the real
weight *or* the nilpotent logarithm. Neither alone need detect it. -/
theorem nontrivial_iff (i : Fin n) : T i ≠ 1 ↔ ∃ ψ : Character T,
    0 < weight (ψ.val i) ∨ monodromyLog (unip hc ψ i) ≠ 0 := by
  constructor
  · intro hn
    by_contra! he
    apply hn
    have hb (ψ : Character T) : restricted hc ψ i = 1 := by
      have hz := le_antisymm (he ψ).1 (weight_range _).1
      have hx := weight_turn (hspec ψ i)
      rw [hz,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero] at hx
      have hu := (monodromyLog_spec (unip_nil hc ψ i (char_ne hspec ψ i))).2
      rw [(he ψ).2,IsNilpotent.exp_zero,unip,← hx,inv_one,one_smul] at hu
      exact hu.symm
    apply LinearMap.ext
    intro v
    conv_lhs => rw [← sum_components hc v,map_sum]
    rw [Module.End.one_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) (sum_components hc v)
    exact fun ψ _ ↦ congrArg Subtype.val (DFunLike.congr_fun (hb ψ) (component hc ψ v))
  · rintro ⟨ψ,hψ⟩ hid
    obtain ⟨v,hv⟩ := (eigenvalue ψ i).exists_hasEigenvector
    have h := hv.apply_eq_smul
    rw [hid,Module.End.one_apply] at h
    have hx : ψ.val i = 1 := smul_left_injective ℂ hv.2 (h.symm.trans (one_smul ℂ v).symm)
    have hu : unip hc ψ i = 1 := by
      rw [unip,hx,inv_one,one_smul]
      exact LinearMap.ext fun u ↦ Subtype.ext (DFunLike.congr_fun hid u.val)
    simp [hx,weight,hu,log_identity] at hψ

/-- Weighted sum rather than a Pythagorean identity: the splitting need not
be orthogonal for the Hodge metric or for the background norm. -/
def weightedSize (A : Finset (Fin n)) (t : Cn n) (v : B) : ℝ :=
  ∑ ψ : Character T, mass A ψ.val t * ‖component hc ψ v‖

theorem mass_nonneg (A : Finset (Fin n)) (x : Fin n → ℂ) (t : Cn n) : 0 ≤ mass A x t :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

theorem weightedSize_nonneg (A : Finset (Fin n)) (t : Cn n) (v : B) : 0 ≤ weightedSize hc A t v :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mass_nonneg _ _ _) (norm_nonneg _)

theorem weightedSize_block (A : Finset (Fin n)) (t : Cn n) (v : block T χ) :
    weightedSize hc A t v.val = mass A χ.val t * ‖v‖ := by
  unfold weightedSize
  rw [Finset.sum_eq_single χ]
  · change _ * ‖(assemble hc).symm v.val χ‖ = _
    rw [split_single,Pi.single_eq_same]
  · intro ψ _ he
    change _ * ‖(assemble hc).symm v.val ψ‖ = _
    rw [split_single,Pi.single_eq_of_ne he,norm_zero,mul_zero]
  · simp

theorem blockGauge_bound (ht : ∀ i ∈ A, t i ≠ 0) (v : block T χ) :
    ‖blockGauge hc hspec χ A (logBranch A t) v‖ ≤
      gaugeBound (unip hc χ) t A.toList * (mass A χ.val t * ‖v‖) ∧
    mass A χ.val t * ‖v‖ ≤
      gaugeBound (unip hc χ) t A.toList * ‖blockGauge hc hspec χ A (logBranch A t) v‖ := by
  rw [blockGauge_apply,norm_smul,scalar_norm χ.val ht]
  let hu := fun i ↦ unip_nil hc χ i (char_ne hspec χ i)
  have h := (gauge_bound hu A t (gauge A hu (logBranch A t) v)).2
  rw [LinearEquiv.symm_apply_apply] at h
  simp only [mul_left_comm (gaugeBound (unip hc χ) t A.toList) (mass A χ.val t)]
  exact ⟨mul_le_mul_of_nonneg_left (gauge_bound hu A t v).1 (mass_nonneg _ _ _),
    mul_le_mul_of_nonneg_left h (mass_nonneg _ _ _)⟩

private def overall (A : Finset (Fin n)) (t : Cn n) : ℝ :=
  ∑ ψ : Character T, (1 + ‖component hc ψ‖) * gaugeBound (unip hc ψ) t A.toList

private theorem overall_nonneg (A : Finset (Fin n)) (t : Cn n) : 0 ≤ overall hc A t :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (gaugeBound_nonneg _ _ _)

private theorem overall_slow {X : Type*} {l : Filter X} {p : X → Cn n}
    (hp : ∀ᶠ x in l, p x ∈ sncSubbox A s) :
    Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (overall hc A ∘ p) := by
  apply Deng.Slow.sum_of_nonneg_radius (f := fun ψ x ↦ (1 + ‖component hc ψ‖) *
    gaugeBound (unip hc ψ) (p x) A.toList) ((radius_pos hp).mono fun _ h ↦ h.le)
  intro ψ
  exact (gaugeBound_slow (unip hc ψ) hp).bounded_mul (B := 1 + ‖component hc ψ‖) (by positivity)
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ gaugeBound_nonneg _ _ _)

private theorem fullGauge_bound (ht : ∀ i ∈ A, t i ≠ 0) (v : B) :
    ‖fullGauge hc hspec A (logBranch A t) v‖ ≤ overall hc A t * weightedSize hc A t v ∧
    weightedSize hc A t v ≤ overall hc A t * ‖fullGauge hc hspec A (logBranch A t) v‖ := by
  let w := fullGauge hc hspec A (logBranch A t) v
  let G := fun ψ ↦ gaugeBound (unip hc ψ) t A.toList
  have hg (ψ) : 0 ≤ G ψ := gaugeBound_nonneg _ _ _
  have upper (ψ) : G ψ ≤ overall hc A t := by
    refine (le_mul_of_one_le_left (hg ψ) (le_add_of_nonneg_right (norm_nonneg (component hc ψ)) :
      1 ≤ 1 + ‖component hc ψ‖)).trans ?_
    exact Finset.single_le_sum (f := fun η ↦ (1 + ‖component hc η‖) * G η)
      (fun η _ ↦ mul_nonneg (by positivity) (hg η)) (Finset.mem_univ ψ)
  have h (ψ) := blockGauge_bound hc hspec ψ ht (component hc ψ v)
  constructor
  · calc
      ‖w‖ = ‖∑ ψ : Character T, (component hc ψ w : B)‖ := congrArg norm (sum_components hc w).symm
      _ ≤ _ := norm_sum_le _ _
      _ ≤ overall hc A t * weightedSize hc A t v := by
        rw [weightedSize,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro ψ _
        change ‖component hc ψ (fullGauge hc hspec A (logBranch A t) v)‖ ≤ _
        rw [component_gauge]
        exact (h ψ).1.trans (mul_le_mul_of_nonneg_right (upper ψ)
          (mul_nonneg (mass_nonneg _ _ _) (norm_nonneg _)))
  · rw [overall,Finset.sum_mul,weightedSize]
    apply Finset.sum_le_sum
    intro ψ _
    refine (h ψ).2.trans ?_
    rw [← component_gauge,mul_comm (1 + ‖component hc ψ‖),mul_assoc]
    exact mul_le_mul_of_nonneg_left (((component hc ψ).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg w))) (hg ψ)

/-- The same slow factor works for every vector, even when the components
of the vector have different, possibly irrational, weights. -/
theorem weighted_bound {q : Cn n → Flag M} (hq : ∀ y ∈ logBox A ρ, HAt q y)
    (hs : 0 < s) (hsρ : s < ρ) :
    ∃ K : Cn n → ℝ, (∀ t, 0 ≤ K t) ∧
      (∀ t ∈ sncSubbox A s, ∀ v,
        hodgeNorm (q (logBranch A t)) (fullGauge hc hspec A (logBranch A t) v) ≤
          K t * weightedSize hc A t v ∧
        weightedSize hc A t v ≤
          K t * hodgeNorm (q (logBranch A t)) (fullGauge hc hspec A (logBranch A t) v)) ∧
      ∀ {X : Type*} {l : Filter X} {p : X → Cn n}, (∀ᶠ x in l, p x ∈ sncSubbox A s) →
        Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (K ∘ p) := by
  obtain ⟨C,hC,hb,hslow⟩ := exists_snc_slow_bound hq hs hsρ
  have h0 (t) := zero_le_one.trans (hC t)
  refine ⟨fun t ↦ C t * overall hc A t,fun t ↦ mul_nonneg (h0 t) (overall_nonneg _ _ _),?_,?_⟩
  · intro t ht v
    have h := fullGauge_bound hc hspec (A := A) (t := t) (fun i hi ↦ (ht i).2 hi) v
    have hw := hb t ht (fullGauge hc hspec A (logBranch A t) v)
    constructor
    · rw [mul_assoc]; exact hw.1.trans (mul_le_mul_of_nonneg_left h.1 (h0 t))
    · change _ ≤ C t * overall hc A t * _
      rw [mul_comm (C t),mul_assoc]
      exact h.2.trans (mul_le_mul_of_nonneg_left hw.2 (overall_nonneg _ _ _))
  · intro X l p hp
    exact (hslow hp).mul (overall_slow hc hp) (radius_pos hp)
      (Eventually.of_forall fun _ ↦ h0 _) (Eventually.of_forall fun _ ↦ overall_nonneg _ _ _)

/-! ### The exponent gap and extension across all faces

Finiteness is used only for the set of joint weights. The weights themselves
can be irrational. Comparing with a common exponent strictly below one
allows the SNC removal theorem even though the inverse scalar need not be slow.
-/
theorem weight_gap (T : Fin n → Module.End ℂ B) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ χ : Character T, ∀ i, weight (χ.val i) ≤ b := by
  let S : Finset ℝ := insert 0 (Finset.univ.image fun p : Character T × Fin n ↦ weight (p.1.val p.2))
  have h0 : 0 ∈ S := Finset.mem_insert_self _ _
  obtain ⟨b,hb,hmax⟩ := S.exists_max_image id ⟨0,h0⟩
  refine ⟨b,hmax _ h0,?_,fun χ i ↦ hmax _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(χ,i),Finset.mem_univ _,rfl⟩))⟩
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact one_pos
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
    exact (weight_range _).2

private theorem mass_bounds (x : Fin n → ℂ) {b : ℝ} (hb : b < 1)
    (h : ∀ i, weight (x i) ≤ b) (ht : t ∈ sncSubbox A s) :
    (∏ i ∈ A, ‖t i‖) ^ b ≤ (max 1 s) ^ A.card * mass A x t ∧ mass A x t ≤ (max 1 s) ^ A.card := by
  have aux {u y : ℝ} (hu : 0 ≤ u) (hu' : u ≤ s) (hy : 0 ≤ y) (hy' : y ≤ 1) :
      u ^ y ≤ max 1 s := by
    refine (Real.rpow_le_rpow hu (hu'.trans (le_max_right 1 s)) hy).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 s) hy').trans_eq (Real.rpow_one _)
  constructor
  · rw [← Real.finsetProd_rpow A (fun i ↦ ‖t i‖) (fun i _ ↦ norm_nonneg _),
      ← Finset.prod_const,mass,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun i hi ↦ ?_
    have hp := norm_pos_iff.mpr ((ht i).2 hi)
    calc
      ‖t i‖ ^ b = ‖t i‖ ^ (b - weight (x i)) * ‖t i‖ ^ weight (x i) := by
        rw [← Real.rpow_add hp,sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (aux hp.le (ht i).1 (sub_nonneg.mpr (h i)) ((sub_le_self b (weight_range _).1).trans hb.le))
        (Real.rpow_nonneg hp.le _)
  · rw [← Finset.prod_const,mass]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun i _ ↦
      aux (norm_nonneg _) (ht i).1 (weight_range _).1 (weight_range _).2.le

theorem weightedSize_bounds (A : Finset (Fin n)) (s : ℝ) :
    ∃ b D : ℝ, b < 1 ∧ 0 < D ∧ ∀ t ∈ sncSubbox A s, ∀ v : B,
      (∏ i ∈ A, ‖t i‖) ^ b * ‖v‖ ≤ D * weightedSize hc A t v ∧
      weightedSize hc A t v ≤ D * ‖v‖ := by
  obtain ⟨b,_,hb,h⟩ := weight_gap T
  let C := (max 1 s) ^ A.card
  let J := ∑ ψ : Character T, C * ‖component hc ψ‖
  have hC : 0 < C := pow_pos (lt_of_lt_of_le one_pos (le_max_left 1 s)) _
  have hJ : 0 ≤ J := Finset.sum_nonneg fun ψ _ ↦ mul_nonneg hC.le (norm_nonneg (component hc ψ))
  refine ⟨b,C+J,hb,by positivity,?_⟩
  intro t ht v
  have he (ψ : Character T) := mass_bounds ψ.val hb (h ψ) ht
  constructor
  · have hv : ‖v‖ ≤ ∑ ψ : Character T, ‖component hc ψ v‖ := by
      exact (congrArg norm (sum_components hc v).symm).le.trans (norm_sum_le _ _)
    refine (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ : C ≤ C + J)
      (weightedSize_nonneg hc A t v))
    rw [weightedSize,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ψ _
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (he ψ).1 (norm_nonneg _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le : J ≤ C + J)
      (norm_nonneg _))
    unfold J weightedSize
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ψ _
    rw [mul_assoc]
    exact mul_le_mul (he ψ).2 ((component hc ψ).le_opNorm v) (norm_nonneg _) hC.le

/-- The corrected frame grows slowly. Its inverse can have genuine power
singularities, but their joint exponent is strictly below the first pole. -/
theorem subpolar_bound {q : Cn n → Flag M} (hq : ∀ y ∈ logBox A ρ, HAt q y)
    (hs : 0 < s) (hsρ : s < ρ) :
    ∃ (b : ℝ) (K : Cn n → ℝ), b < 1 ∧ (∀ t, 0 ≤ K t) ∧
      (∀ t ∈ sncSubbox A s, ∀ v,
        hodgeNorm (q (logBranch A t)) (fullGauge hc hspec A (logBranch A t) v) ≤ K t * ‖v‖ ∧
        (∏ i ∈ A, ‖t i‖) ^ b * ‖v‖ ≤
          K t * hodgeNorm (q (logBranch A t)) (fullGauge hc hspec A (logBranch A t) v)) ∧
      ∀ {X : Type*} {l : Filter X} {p : X → Cn n}, (∀ᶠ x in l, p x ∈ sncSubbox A s) →
        Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (K ∘ p) := by
  obtain ⟨K,hK,hb,hslow⟩ := weighted_bound hc hspec hq hs hsρ
  obtain ⟨b,D,hb1,hD,hd⟩ := weightedSize_bounds hc A s
  refine ⟨b,fun t ↦ D * K t,hb1,fun t ↦ mul_nonneg hD.le (hK t),?_,?_⟩
  · intro t ht v
    constructor
    · change _ ≤ D * K t * ‖v‖
      rw [mul_comm D,mul_assoc]
      exact (hb t ht v).1.trans (mul_le_mul_of_nonneg_left (hd t ht v).2 (hK t))
    · rw [mul_assoc D]
      exact (hd t ht v).1.trans (mul_le_mul_of_nonneg_left (hb t ht v).2 hD.le)
  · intro X l p hp
    exact (hslow hp).bounded_mul (b := fun _ ↦ D) hD (Eventually.of_forall fun _ ↦ le_rfl)
      (Eventually.of_forall fun _ ↦ hK _)

private theorem slow_to_subpolar {X : Type*} {l : Filter X} {R K F V : X → ℝ} {b : ℝ}
    (hb : b < 1) (hr : ∀ᶠ x in l, 0 < R x) (hk : Deng.Slow l R K) (hf : Deng.Slow l R F)
    (hk0 : ∀ x, 0 ≤ K x) (hf0 : ∀ x, 0 ≤ F x)
    (h : ∀ᶠ x in l, R x ^ b * V x ≤ K x * F x) :
    ∃ α C : ℝ, α < 1 ∧ 0 < C ∧ ∀ᶠ x in l, V x ≤ C * R x ^ (-α) := by
  obtain ⟨ε,hε,hε'⟩ := exists_between (show (0 : ℝ) < 1-b by linarith)
  obtain ⟨C,hC,hc⟩ := hk.mul hf hr (Eventually.of_forall hk0) (Eventually.of_forall hf0) ε hε
  refine ⟨ε+b,C,by linarith,hC,?_⟩
  filter_upwards [hc,h,hr] with x hx hv hrt
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hrt b)
  refine hv.trans (hx.trans_eq ?_)
  rw [mul_left_comm (R x ^ b),← Real.rpow_add hrt,show b + -(ε+b) = -ε by ring]

/-- Subpolynomial growth in the actual corrected metric forces an analytic
coefficient germ, not merely a meromorphic germ; conversely any such germ works. -/
theorem generalGauge_extension {q : Cn n → Flag M} (hq : ∀ y ∈ logBox A ρ, HAt q y)
    (hρ : 0 < ρ) {v : Cn n → B} (hv : AnalyticOnNhd ℂ v (sncBox A ρ)) :
    (∀ x ∈ interiorBox n ρ, (∏ i ∈ A, x i) = 0 →
      Deng.Slow (𝓝[offAxes A] x) (fun t ↦ ∏ i ∈ A, ‖t i‖)
        (fun t ↦ hodgeNorm (q (logBranch A t)) (fullGauge hc hspec A (logBranch A t) (v t)))) ↔
    ∃ g, AnalyticOnNhd ℂ g (interiorBox n ρ) ∧ Set.EqOn g v (sncBox A ρ) ∧
      ∀ f, AnalyticOnNhd ℂ f (interiorBox n ρ) → Set.EqOn f v (sncBox A ρ) →
        Set.EqOn f g (interiorBox n ρ) := by
  let := FiniteDimensional.complete ℂ B
  refine Iff.trans ?_ (slow_snc_iff_extension hq hρ hv)
  refine forall_congr' fun x ↦ forall_congr' fun hx ↦ forall_congr' fun _ ↦ ?_
  obtain ⟨s,hxs,hsρ⟩ := exists_between ((pi_norm_lt_iff hρ).mpr hx)
  have hs := (norm_nonneg x).trans_lt hxs
  have hp : ∀ᶠ t in 𝓝[offAxes A] x, t ∈ sncSubbox A s :=
    (eventually_sncBox A (show x ∈ interiorBox n s from (pi_norm_lt_iff hs).mp hxs)).mono
      fun _ h i ↦ ⟨(h i).1.le,(h i).2⟩
  have hr := radius_pos (p := fun t ↦ t) hp
  have hreg := (eventually_sncBox A hx).mono fun t ht ↦ hv t ht
  obtain ⟨b,K,hb,hK,hd,hslow⟩ := subpolar_bound hc hspec hq hs hsρ
  have h := hslow (p := fun t ↦ t) hp
  constructor
  · intro hH
    obtain ⟨α,C,hα,_,hC⟩ := slow_to_subpolar (V := norm ∘ v) hb hr h hH
      (fun _ ↦ hK _) (fun _ ↦ Real.sqrt_nonneg _) (hp.mono fun t ht ↦ (hd t ht (v t)).2)
    apply (slow_snc_iff_analyticAt hq hρ hx hreg).mpr
    apply Deng.removable_snc_of_rpow (s := A) hreg (C := C) hα
    filter_upwards [hC] with t ht
    rw [norm_prod]; exact ht
  · intro hh
    have hv' := (slow_snc_hodgeNorm_iff hq hs hsρ (p := fun t ↦ t) hp v).mp hh
    apply (h.mul hv' hr (Eventually.of_forall fun _ ↦ hK _)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).mono
    exact hp.mono fun t ht ↦ (hd t ht (v t)).1

end Higgs.Plucker.GeneralSNC

/-! ### Application to the actual selected frame and its anchored fibre -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace Higgs.Plucker.GeneralSNC
open Deng
variable {k : ℕ} {M : Model (Cn k)} {T : Fin n → Module.End ℂ (Cn k)}
    (hc : ∀ i j, Commute (T i) (T j)) (hspec : ∀ χ : Character T, ∀ i, ‖χ.val i‖ = 1)

/-- Hilbert coordinates only measure the norm; no holomorphic or orthogonal
choice of those coordinates as the base point varies is used. -/
def generalMeter (A : Finset (Fin n)) (q : Cn n → Flag M) (t : Cn n) :
    Cn k →ₗ[ℂ] EuclideanSpace ℂ (Fin k) :=
  (hodgeMeter (q (logBranch A t))).comp (fullGauge hc hspec A (logBranch A t)).toLinearMap

@[simp] theorem norm_generalMeter (A : Finset (Fin n)) (q : Cn n → Flag M) (t : Cn n) (v : Cn k) :
    ‖generalMeter hc hspec A q t v‖ =
      hodgeNorm (q (logBranch A t)) (fullGauge hc hspec A (logBranch A t) v) :=
  norm_hodgeMeter _ _

/-- Genuine freeness over the analytic local ring at every point of a chart,
including partial faces. No power bound on an inverse frame is supplied. -/
theorem general_weight_basis {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt}
    (hD : SNC Y.π D) (hU : IsOpen U) {q : Cn n → Flag M} (hq : ∀ z ∈ logBox A ρ, HAt q z)
    (hρ : 0 < ρ) (t : Y.ratPt → Cn n) (ht : HolOn t U)
    (hi : ∀ x ∈ U, t x ∈ interiorBox n ρ)
    (ho : ∀ p : OffOn D U, t p.val.val ∈ sncBox A ρ)
    (he : ∀ y ∈ U, ∃ a : Equation D y, ∀ z ∈ U, a.radius z = ∏ i ∈ A, ‖t z i‖) :
    let m := fun p : OffOn D U ↦ generalMeter hc hspec A q (t p.val.val)
    ∃ hw : ∀ i, ZeroWeight m (flatColumn i),
      ∀ y, ∀ hy : y ∈ U, Function.Bijective (weightMap (fun i ↦ (hw i).near (hU.mem_nhds hy))) := by
  intro m
  let w := fun p : OffOn D U ↦ t p.val.val
  have bounds (y) (hy : y ∈ U) : ∃ (a : Equation D y) (b : ℝ) (K : OffOn D U → ℝ),
      b < 1 ∧ Slow (punctOn D y U) (fun p ↦ a.radius p.val.val) K ∧
      (∀ p, 0 ≤ K p) ∧ ∀ᶠ p in punctOn D y U, ∀ v,
        ‖m p v‖ ≤ K p * ‖v‖ ∧ a.radius p.val.val ^ b * ‖v‖ ≤ K p * ‖m p v‖ := by
    obtain ⟨δ,hδ,hδρ⟩ := exists_between ((pi_norm_lt_iff hρ).mpr (hi y hy))
    have hpos := (norm_nonneg _).trans_lt hδ
    have hδ' : t y ∈ interiorBox n δ := (pi_norm_lt_iff hpos).mp hδ
    have hp : ∀ᶠ p in punctOn D y U, w p ∈ sncSubbox A δ := by
      have hm := (ht hy).continuousAt.tendsto.comp ((punct_nhds D y).comp (punctOn_val D y U))
      filter_upwards [hm.eventually (open_interiorBox.eventually_mem hδ')] with p h i
      exact ⟨(h i).le,(ho p i).2⟩
    obtain ⟨b,K,hb,hK,hd,hs⟩ := subpolar_bound hc hspec hq hpos hδρ
    obtain ⟨a,ha⟩ := he y hy
    have eq (p : OffOn D U) : a.radius p.val.val = ∏ i ∈ A, ‖w p i‖ := ha _ p.property
    refine ⟨a,b,K ∘ w,hb,?_,fun p ↦ hK _,?_⟩
    · simp only [eq]; exact hs hp
    · filter_upwards [hp] with p hp' v
      simp only [m,norm_generalMeter,eq]; exact hd _ hp' v
  have hw (i : Fin k) : ZeroWeight m (flatColumn i) := by
    refine ⟨fun _ _ ↦ regAt_const,fun y hy c ↦ ?_⟩
    obtain ⟨a,b,K,_,hs,_,hb⟩ := bounds y hy
    rw [Slow.offOn_equation_iff hD.isClosed c a]
    apply hs.mono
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
    obtain ⟨a,b,K,hb,hs,hK,hd⟩ := bounds y hy
    have hr := (punctOn_val D y U).eventually ((punct_val D y).eventually (a.pos hD.isClosed))
    obtain ⟨α,C,hα,hC,hc'⟩ := slow_to_subpolar (V := norm ∘ v) hb hr hs (hv.2.self_of_nhds a)
      hK (fun _ ↦ norm_nonneg _) (hd.mono fun p hp ↦ (hp (v p)).2)
    have H (i : Fin k) : ∃! u : HolOs y, ∀ᶠ p in punctOn D y U, u.rep p.val.val = v p i := by
      apply existsUnique_offOn_snc hD hU hy (hv.1.mono fun _ hp ↦ hp i)
      intro c
      refine ⟨α,?_⟩
      obtain ⟨C',hC',hh⟩ := offOn_subpolar_change hD.isClosed a c (f := norm ∘ v) hC hc'
      exact ⟨C',hα,hC',hh.mono fun p hp ↦ (norm_le_pi_norm (v p) i).trans hp⟩
    choose u hu using fun i ↦ (H i).exists
    refine ⟨u,Subtype.ext ?_⟩
    rw [flat_weightMap_apply]
    exact Germ.coe_eq.mpr ((eventually_all.mpr hu).mono fun _ hp ↦ funext hp)

end Higgs.Plucker.GeneralSNC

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

open Higgs.Plucker.GeneralSNC
namespace BoxMarking
variable {r h a} (m : r.BoxMarking h a φ A ρ s)

theorem transition_isometry {i : Fin n} (hi : i ∈ A) {z : Cn n} (hz : z ∈ logBox A ρ) (v : B) :
    hodgeNorm (m.q (step i z)) (m.transition i v) = hodgeNorm (m.q z) v := by
  rw [m.transition_apply hi hz,← m.meter_down (step_mem hi hz),step_proj hi,m.meter_down hz,
    LinearEquiv.symm_apply_apply]

/-- No rational structure, lattice or arithmetic condition on the monodromy. -/
theorem transition_unit (i : Fin n) {u : ℂ} (hu : (m.transition i).HasEigenvalue u) : ‖u‖ = 1 := by
  by_cases hi : i ∈ A
  · let f := Mixed.line A s i
    have hm {w : ℂ} (hw : -Real.log ρ < w.re) : f w ∈ logBox A ρ :=
      Mixed.line_mem hi m.hs m.hsρ hw
    have ha (w) : AnalyticAt ℂ f w := by
      apply analyticAt_pi_iff.mpr
      intro j
      by_cases hj : j = i
      · subst j; simp only [Mixed.line,Function.update_self]; exact analyticAt_id
      · simp only [Mixed.line,Function.update_of_ne hj]; exact analyticAt_const
    apply horizontal_spectrum (c := -Real.log ρ) (F := m.q ∘ f)
      (fun w hw ↦ (m.horiz _ (hm hw)).comp (ha w)) _ hu
    intro w hw v
    have he : f (w + Unipotent.turn) = step i (f w) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [f,Mixed.line]
      · simp only [f,Mixed.line,Function.update_of_ne hj,step_other hj]
    rw [Function.comp_apply,he]; exact m.transition_isometry hi (hm hw) v
  · obtain ⟨v,hv⟩ := hu.exists_hasEigenvector
    have e := hv.apply_eq_smul
    rw [show m.transition i = 1 by simp [transition,hi],Module.End.one_apply] at e
    have h1 : u = 1 := smul_left_injective ℂ hv.2 (e.symm.trans (one_smul ℂ v).symm)
    rw [h1,norm_one]

theorem character_unit (χ : GeneralSNC.Character m.transition) (i : Fin n) : ‖χ.val i‖ = 1 :=
  m.transition_unit i (eigenvalue χ i)

/-- The frame is an isomorphism of the *whole* fibre, not just a collection of sections. -/
def generalFrame (t : Cn n) : B ≃ₗ[ℂ] E₀ :=
  (fullGauge m.commute m.character_unit A (logBranch A t)).trans (r.markingToFibre a (m.σ (logBranch A t)))

theorem generalFrame_down {z : Cn n} (hz : z ∈ logBox A ρ) :
    m.generalFrame (logProjection A z) =
      (fullGauge m.commute m.character_unit A z).trans (r.markingToFibre a (m.σ z)) := by
  apply box_principal (fun w ↦ (fullGauge m.commute m.character_unit A w).trans
    (r.markingToFibre a (m.σ w))) ?_ hz
  intro i hi w hw
  ext v
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,fullGauge_step _ _ hi,
    m.transition_apply hi hw,LinearEquiv.apply_symm_apply]

theorem generalFrame_bound {δ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ) :
    ∃ K : Cn n → ℝ, (∀ t, 0 ≤ K t) ∧
      (∀ t ∈ sncSubbox A δ, ∀ z, logProjection A z = t → ∀ v,
        hodgeNorm (m.q z) (fullGauge m.commute m.character_unit A z v) ≤
          K t * weightedSize m.commute A t v ∧
        weightedSize m.commute A t v ≤
          K t * hodgeNorm (m.q z) (fullGauge m.commute m.character_unit A z v)) ∧
      ∀ {X : Type*} {l : Filter X} {p : X → Cn n}, (∀ᶠ x in l, p x ∈ sncSubbox A δ) →
        Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (K ∘ p) := by
  obtain ⟨K,hK,hb,hs⟩ := weighted_bound m.commute m.character_unit m.horiz hδ hδρ
  refine ⟨K,hK,?_,hs⟩
  intro t ht z hz v
  subst t
  have hm : z ∈ logBox A ρ := by
    rw [← preimage_sncBox (m.hs.trans m.hsρ)]
    exact fun i ↦ ⟨(ht i).1.trans_lt hδρ,(ht i).2⟩
  have he : hodgeNorm (m.q z) (fullGauge m.commute m.character_unit A z v) =
      m.meter (logProjection A z) (m.generalFrame (logProjection A z) v) := by
    rw [m.meter_down hm,m.generalFrame_down hm,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rw [he]
  simpa only [meter,generalFrame,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using hb _ ht v

/-- Single-block form in the actual metric; the same factor works for all characters. -/
theorem generalFrame_character_bound {δ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ) :
    ∃ K : Cn n → ℝ, (∀ t, 0 ≤ K t) ∧
      (∀ t ∈ sncSubbox A δ, ∀ χ : GeneralSNC.Character m.transition, ∀ v : block m.transition χ,
        m.meter t (m.generalFrame t v.val) ≤ K t * (mass A χ.val t * ‖v‖) ∧
        mass A χ.val t * ‖v‖ ≤ K t * m.meter t (m.generalFrame t v.val)) ∧
      ∀ {X : Type*} {l : Filter X} {p : X → Cn n}, (∀ᶠ x in l, p x ∈ sncSubbox A δ) →
        Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (K ∘ p) := by
  obtain ⟨K,hK,hb,hs⟩ := weighted_bound m.commute m.character_unit m.horiz hδ hδρ
  refine ⟨K,hK,?_,hs⟩
  intro t ht χ v
  have hv := hb t ht v.val
  rw [weightedSize_block] at hv
  simpa only [meter,generalFrame,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using hv

private theorem local_branch_mem {t w : Cn n} (ht : t ∈ sncBox A ρ) (hw : w ∈ sncBox A ρ)
    (hρ : 0 < ρ) : boxBranch A t w ∈ logBox A ρ := by
  rw [← preimage_sncBox hρ,Set.mem_preimage,boxBranch_proj ht hw]; exact hw

/-- Use the flat real frame change, *before* any block splitting, on a
small ball where one choice of logarithm is analytic. -/
theorem generalFrame_germ {t : Cn n} (ht : t ∈ sncBox A ρ) {W : Set (Cn n)} (hW : W ∈ 𝓝 t)
    {τ : Cn n → r.V} (hτ : ContinuousOn τ W) (he : ∀ w ∈ W, r.v (τ w) = φ w) :
    ∃ d : B ≃ₗ[ℂ] B, ∀ᶠ w in 𝓝 t,
      (m.generalFrame w).trans (r.markingToFibre a (τ w)).symm =
        (fullGauge m.commute m.character_unit A (boxBranch A t w)).trans d := by
  obtain ⟨ε,hε,hm⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (inter_mem
    ((sncBox_open A).mem_nhds ht) (boxBranch_analytic ht).eventually_analyticAt))
  let U := ball t ε
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_ball
  let y : U → Cn n := fun w ↦ boxBranch A t w.val
  have hy : Continuous y := by
    change Continuous (U.domRestrict (boxBranch A t))
    apply continuousOn_iff_continuous_domRestrict.mp
    exact fun w hw ↦ (hm hw).2.2.continuousAt.continuousWithinAt
  have hy' (w : U) : y w ∈ logBox A ρ := local_branch_mem ht (hm w.property).2.1 (m.hs.trans m.hsρ)
  have hσ (w : U) : r.v (m.σ (y w)) = φ w.val := by
    rw [m.proj _ (hy' w),show logProjection A (y w) = w.val from boxBranch_proj ht (hm w.property).2.1]
  have hτ' (w : U) := he w.val (hm w.property).1
  have hl := r.frameChange_locallyConstant (p := fun w : U ↦ φ w.val)
    (σ := fun w ↦ m.σ (y w)) (τ := fun w ↦ τ w.val) (m.cont.comp_continuous hy hy')
    (hτ.comp_continuous continuous_subtype_val (fun w ↦ (hm w.property).1)) hσ hτ'
  let D (w : U) := r.recoordinate a (m.σ (y w)) (τ w.val)
  have hD (w : U) : D w = (a.trans (LinearEquiv.baseChange ℝ ℂ N₀ N₀
      (r.frameChange ⟨_,hσ w⟩ ⟨_,hτ' w⟩))).trans a.symm := by
    unfold D
    rw [r.frameChange_complex,recoordinate,markingToFibre,markingToFibre,
      r.coord_eq rfl (hσ w),r.coord_eq rfl (hτ' w)]; rfl
  let t₀ : U := ⟨t,mem_ball_self hε⟩
  refine ⟨D t₀,?_⟩
  filter_upwards [ball_mem_nhds t hε] with w hw
  have hd := m.generalFrame_down (hy' ⟨w,hw⟩)
  change m.generalFrame (logProjection A (boxBranch A t w)) = _ at hd
  rw [boxBranch_proj ht (hm hw).2.1] at hd
  have hf : D ⟨w,hw⟩ = D t₀ := by
    rw [hD,hD,hl.apply_eq_of_preconnectedSpace ⟨w,hw⟩ t₀]
  rw [hd,← hf]; rfl

theorem generalFrame_analytic {t : Cn n} (ht : t ∈ sncBox A ρ) {W : Set (Cn n)} (hW : W ∈ 𝓝 t)
    {τ : Cn n → r.V} (hτ : ContinuousOn τ W) (he : ∀ w ∈ W, r.v (τ w) = φ w)
    {v : Cn n → B} (hv : AnalyticAt ℂ v t) :
    AnalyticAt ℂ (fun w ↦ (r.markingToFibre a (τ w)).symm (m.generalFrame w (v w))) t ∧
    AnalyticAt ℂ (fun w ↦ (m.generalFrame w).symm (r.markingToFibre a (τ w) (v w))) t := by
  obtain ⟨d,hd⟩ := m.generalFrame_germ ht hW hτ he
  have hb := boxBranch_analytic ht
  constructor
  · apply (((LinearMap.toContinuousLinearMap d.toLinearMap).analyticAt _).comp
      (fullGauge_analytic m.commute m.character_unit A hb hv).1).congr
    filter_upwards [hd] with w hw
    exact DFunLike.congr_fun hw.symm (v w)
  · apply (fullGauge_analytic m.commute m.character_unit A hb
      (((LinearMap.toContinuousLinearMap d.symm.toLinearMap).analyticAt _).comp hv)).2.congr
    filter_upwards [hd] with w hw
    exact DFunLike.congr_fun (congrArg LinearEquiv.symm hw.symm) (v w)

theorem generalHol_iff (v : Cn n → E₀) : r.HolBoxSection a φ A ρ v ↔
    AnalyticOnNhd ℂ (fun t ↦ (m.generalFrame t).symm (v t)) (sncBox A ρ) := by
  constructor
  · intro hv t ht
    obtain ⟨W,τ,hW,hτ,hc,ha⟩ := hv t ht
    simpa only [LinearEquiv.apply_symm_apply] using (m.generalFrame_analytic ht hW hτ hc ha).2
  · intro hv t ht
    let W := {w | w ∈ sncBox A ρ ∧ AnalyticAt ℂ (boxBranch A t) w}
    have hW : W ∈ 𝓝 t := inter_mem ((sncBox_open A).mem_nhds ht) (boxBranch_analytic ht).eventually_analyticAt
    have hτ : ContinuousOn (m.σ ∘ boxBranch A t) W := m.cont.comp
      (fun _ hw ↦ hw.2.continuousAt.continuousWithinAt) (fun _ hw ↦ local_branch_mem ht hw.1 (m.hs.trans m.hsρ))
    have hc (w) (hw : w ∈ W) : r.v ((m.σ ∘ boxBranch A t) w) = φ w := by
      rw [Function.comp_apply,m.proj _ (local_branch_mem ht hw.1 (m.hs.trans m.hsρ)),boxBranch_proj ht hw.1]
    refine ⟨W,_,hW,hτ,hc,?_⟩
    simpa only [LinearEquiv.apply_symm_apply] using (m.generalFrame_analytic ht hW hτ hc (hv t ht)).1

/-- In the chosen convention the half-open weight interval `[0,1)` gives
precisely the lattice of weight zero, including at the intersections. -/
theorem generalZeroWeight_iff (v : Cn n → E₀) :
    (r.HolBoxSection a φ A ρ v ∧ ∀ x ∈ interiorBox n ρ, (∏ i ∈ A, x i) = 0 →
      Deng.Slow (𝓝[offAxes A] x) (fun t ↦ ∏ i ∈ A, ‖t i‖) (fun t ↦ m.meter t (v t))) ↔
    ∃ g : Cn n → B, AnalyticOnNhd ℂ g (interiorBox n ρ) ∧
      (∀ t ∈ sncBox A ρ, m.generalFrame t (g t) = v t) ∧
      ∀ f, AnalyticOnNhd ℂ f (interiorBox n ρ) → (∀ t ∈ sncBox A ρ, m.generalFrame t (f t) = v t) →
        Set.EqOn f g (interiorBox n ρ) := by
  let w := fun t ↦ (m.generalFrame t).symm (v t)
  have eq (t : Cn n) : hodgeNorm (m.q (logBranch A t))
      (fullGauge m.commute m.character_unit A (logBranch A t) (w t)) = m.meter t (v t) := by
    simp only [w,generalFrame,meter,LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply]
  have he (f : Cn n → B) : (∀ t ∈ sncBox A ρ, m.generalFrame t (f t) = v t) ↔ Set.EqOn f w (sncBox A ρ) :=
    ⟨fun h t ht ↦ (LinearEquiv.eq_symm_apply _).mpr (h t ht),
      fun h t ht ↦ (LinearEquiv.eq_symm_apply _).mp (h ht)⟩
  simp only [m.generalHol_iff,he]
  have key (hw : AnalyticOnNhd ℂ w (sncBox A ρ)) :=
    generalGauge_extension m.commute m.character_unit m.horiz (m.hs.trans m.hsρ) hw
  simp only [eq] at key
  constructor
  · rintro ⟨hw,hg⟩; exact (key hw).mp hg
  · intro hg
    have hw : AnalyticOnNhd ℂ w (sncBox A ρ) := by
      obtain ⟨g,hg,hg',_⟩ := hg
      apply AnalyticOnNhd.congr (sncBox_open A) _ hg'
      exact fun t ht ↦ hg t (fun i ↦ (ht i).1)
    exact ⟨hw,(key hw).mpr hg⟩

/-- Real changes of the very same markings as the complex deck operators. -/
def realTransition (i : Fin n) : Module.End ℝ N₀ :=
  if hi : i ∈ A then
    let z := logCenter A s
    have hz : z ∈ logBox A ρ := logCenter_mem A m.hs m.hsρ
    have h₁ := m.proj z hz
    have h₂ : r.v (m.σ (step i z)) = φ (logProjection A z) := by
      rw [m.proj _ (step_mem hi hz),step_proj hi]
    (r.frameChange ⟨_,h₁⟩ ⟨_,h₂⟩).toLinearMap
  else 1

theorem transition_real (i : Fin n) (v : B) :
    (m.realTransition i).baseChange ℂ (a v) = a (m.transition i v) := by
  by_cases hi : i ∈ A
  · let z := logCenter A s
    have hz : z ∈ logBox A ρ := logCenter_mem A m.hs m.hsρ
    have h₁ := m.proj z hz
    have h₂ : r.v (m.σ (step i z)) = φ (logProjection A z) := by
      rw [m.proj _ (step_mem hi hz),step_proj hi]
    rw [realTransition,dite_eq_left hi,← m.transition_eq hi hz]
    change LinearEquiv.baseChange ℝ ℂ N₀ N₀ (r.frameChange ⟨_,h₁⟩ ⟨_,h₂⟩) (a v) = _
    rw [r.frameChange_complex,recoordinate,markingToFibre,markingToFibre,
      r.coord_eq rfl h₁,r.coord_eq rfl h₂]
    simp only [LinearEquiv.coe_coe,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
      LinearEquiv.apply_symm_apply]
  · rw [realTransition,dite_eq_right hi,LinearMap.baseChange_one,transition,ite_eq_right hi]; rfl

theorem real_commute (i j : Fin n) : Commute (m.realTransition i) (m.realTransition j) := by
  have hC : (m.realTransition i * m.realTransition j).baseChange ℂ =
      (m.realTransition j * m.realTransition i).baseChange ℂ := by
    rw [LinearMap.baseChange_mul,LinearMap.baseChange_mul]
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := a.surjective v
    rw [Module.End.mul_apply,Module.End.mul_apply,m.transition_real,m.transition_real,
      m.transition_real,m.transition_real]
    exact congrArg a (DFunLike.congr_fun (m.commute i j).eq x)
  let re : E₀ →ₗ[ℝ] N₀ := (TensorProduct.lid ℝ N₀).toLinearMap.comp
    (TensorProduct.map Complex.reLm (LinearMap.id : Module.End ℝ N₀))
  have hRe (u : N₀) : re ((1 : ℂ) ⊗ₜ[ℝ] u) = u := by simp [re]
  apply LinearMap.ext
  intro v
  have e := DFunLike.congr_fun hC ((1 : ℂ) ⊗ₜ[ℝ] v)
  rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul] at e
  simpa only [hRe] using congrArg re e

theorem real_joint_splitting :
    DirectSum.IsInternal (block (fun i ↦ (m.realTransition i).baseChange ℂ)) :=
  real_splitting m.realTransition m.real_commute

end BoxMarking

open LocalFrames
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)
    {y : D.Z.ratPt} (ι : Fin n ≃ Scheme.Hom.active y.val.support D.boundary.J)
    (C : CrossingChart D.w D.boundary.J y (fun i ↦ (ι i).val))

private theorem route_conjugate {X : Type} [TopologicalSpace X] {x y : X}
    (q : Path x y) (δ : FundamentalGroup X y) :
    let w := Path.Homotopic.Quotient.mk q
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm δ).toPath.trans w = w.trans δ.toPath := by
  intro w
  change (w.trans (δ.toPath.trans w.symm)).trans w = w.trans δ.toPath
  open Path.Homotopic.Quotient in rw [trans_assoc,trans_assoc,symm_trans,trans_refl]

private theorem parallelC_pointwise {x y : P.O.ratPt} (p : Path x x) (q : Path y y)
    (hp : ∀ t, p t = q t) : r.parallelC (.mk p) = r.parallelC (.mk q) := by
  have he : x = y := by simpa using hp 0
  subst y
  rw [show p = q from Path.ext (funext hp)]

omit [IsOpenImmersion j.hom] in
/-- A *single* change of coordinates identifies the deck family with the inverse
of all the based real axis returns. The direction comes from changing markings. -/
theorem crossing_intertwiner
    (m : r.BoxMarking h a (crossingPlot D ι C) (normalAxes n C.dim) C.radius s) :
    ∃ e : B ≃ₗ[ℂ] E₀, ∀ k : Fin n, ∀ v : B,
      LinearEquiv.baseChange ℝ ℂ N₀ N₀ (r.axisReturn D ι C m.hs m.hsρ k).val
        (e (m.transition (k.castAdd C.dim) v)) = e v := by
  let d := axisProduct D ι C
  let g := (⟨(D.v ≫ π).pt,(D.v ≫ π).continuous_pt _⟩ : ContinuousMap D.C.ratPt P.O.ratPt).comp d
  let q := r.route (g (PolyDisc.base n m.hs m.hsρ))
  let w := Path.Homotopic.Quotient.mk q
  let M₀ := r.markingToFibre a m.u
  refine ⟨M₀.trans (r.parallelC w).symm,?_⟩
  intro k v
  let γ := Path.Homotopic.Quotient.mk
    (transverseCircle (axisDisc_hol D ι C m.hs m.hsρ k).continuousOn m.hs m.hsρ)
  let δ := FundamentalGroup.map g (PolyDisc.base n m.hs m.hsρ) (axisClass m.hs m.hsρ k)
  let β := (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm δ
  have ht : β.toPath.trans w = w.trans δ.toPath := route_conjugate q δ
  have hp : r.parallelC δ.toPath = r.parallelC γ := by
    apply r.parallelC_pointwise ((PolyDisc.axis m.hs m.hsρ k).map g.continuous)
      (transverseCircle (axisDisc_hol D ι C m.hs m.hsρ k).continuousOn m.hs m.hsρ)
    intro t
    apply congrArg (D.v ≫ π).pt
    apply congrArg C.u
    refine Prod.ext ?_ rfl
    funext i
    change ((if i = k then Disc.generator m.hs m.hsρ else Path.refl (Disc.point m.hs m.hsρ)) t).val =
      if i = k then circle s t else (s : ℂ)
    split <;> rfl
  have hb : r.parallel β.toPath = (r.axisReturn D ι C m.hs m.hsρ k).val := by
    rw [parallel,r.label_loop]; rfl
  have ht' := congrArg r.parallelC ht
  rw [r.parallelC_comp,r.parallelC_comp,hp] at ht'
  have hu : r.parallelC γ (M₀ (m.transition (k.castAdd C.dim) v)) = M₀ v := by
    obtain ⟨u,hu,he⟩ := r.crossing_transition h a D ι C m k
    unfold M₀
    rw [he,← hu,recoordinate,markingToFibre,markingToFibre,
      r.coord_eq rfl u.property,r.coord_eq rfl (r.hv.monodromy γ u).property,r.coord_transport]
    simp only [LinearEquiv.coe_coe,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
      LinearEquiv.apply_symm_apply]
  rw [← hb]
  apply (r.parallelC w).injective
  change (r.parallelC β.toPath |>.trans (r.parallelC w))
    ((r.parallelC w).symm (M₀ (m.transition (k.castAdd C.dim) v))) =
    r.parallelC w ((r.parallelC w).symm (M₀ v))
  rw [ht',LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hu]

local instance (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    Algebra ℚ (Module.End ℂ W) := Algebra.compHom _ (algebraMap ℚ ℂ)

/-- No choice of a finite cover or assumption on the order of a meridian.
The two ways a component can be detected are allowed to overlap. -/
theorem crossing_weight_or_log
    (m : r.BoxMarking h a (crossingPlot D ι C) (normalAxes n C.dim) C.radius s) (k : Fin n) :
    (ι k).val ∈ D.boundary.selected ↔ ∃ ψ : GeneralSNC.Character m.transition,
      0 < weight (ψ.val (k.castAdd C.dim)) ∨
        monodromyLog (unip m.commute ψ (k.castAdd C.dim)) ≠ 0 := by
  rw [← nontrivial_iff m.commute m.character_unit]
  obtain ⟨e,he⟩ := r.crossing_intertwiner h a D ι C m
  have ht : m.transition (k.castAdd C.dim) = 1 ↔ r.axisReturn D ι C m.hs m.hsρ k = 1 := by
    constructor
    · intro hid
      have hc (v : E₀) : LinearEquiv.baseChange ℝ ℂ N₀ N₀
          (r.axisReturn D ι C m.hs m.hsρ k).val v = v := by
        obtain ⟨u,rfl⟩ := e.surjective v
        simpa only [hid,Module.End.one_apply] using he k u
      apply Subtype.ext
      apply LinearEquiv.ext
      intro v
      have hv := hc ((1 : ℂ) ⊗ₜ[ℝ] v)
      rw [LinearEquiv.baseChange_tmul] at hv
      simpa using congrArg (fun t : E₀ ↦ TensorProduct.lid ℝ N₀
        (TensorProduct.map Complex.reLm LinearMap.id t)) hv
    · intro hid
      apply LinearMap.ext
      intro v
      have hv := he k v
      rw [hid] at hv
      change LinearMap.baseChange ℂ (1 : Module.End ℝ N₀) _ = _ at hv
      rw [LinearMap.baseChange_one,Module.End.one_apply] at hv
      exact e.injective hv
  let d := axisProduct D ι C
  let q := r.route ((D.v ≫ π).pt (d (PolyDisc.base n m.hs m.hsρ)))
  have hsel : r.axisReturn D ι C m.hs m.hsρ k = 1 ↔ (ι k).val ∉ D.boundary.selected :=
    r.lifted_axis_eq_one_iff_omitted D ι m.hs m.hsρ d (C.torus m.hs m.hsρ) q k
  exact (not_not.symm.trans (not_congr hsel.symm)).trans (not_congr ht.symm)

omit [IsOpenImmersion j.hom] in
include h in
/-- The original real meridians themselves commute, split after complexification,
and have unit spectrum, without replacing them by powers. -/
theorem crossing_real_spectrum (hs : 0 < s) (hsρ : s < C.radius) :
    let R := fun i ↦ (r.axisReturn D ι C hs hsρ i).val
    (∀ i j, Commute (R i) (R j)) ∧
    DirectSum.IsInternal (block (fun i ↦ (R i).toLinearMap.baseChange ℂ)) ∧
    ∀ i u, Module.End.HasEigenvalue ((R i).toLinearMap.baseChange ℂ) u → ‖u‖ = 1 := by
  intro R
  let a₀ := (finBasis ℂ E₀).equivFun.symm
  obtain ⟨m⟩ := r.boxMarking_nonempty h a₀ (crossingPlot_hol D ι C) hs hsρ
  obtain ⟨e,he⟩ := r.crossing_intertwiner h a₀ D ι C m
  exact based_real_family R (fun i ↦ m.transition (i.castAdd C.dim)) e
    (fun _ _ ↦ m.commute _ _) (fun _ _ ↦ m.transition_unit _) he

open Deng

variable {k : ℕ} (e : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

/-- On the resolved patch these are statements about the pulled-back metric of
`generalFrame`, not of the multivalued marking or a renormalized metric. -/
def GeneralResolvedWeight
    (m : r.BoxMarking h e (crossingPlot D ι C) (normalAxes n C.dim) C.radius s) : Prop :=
    let E := (Set.range D.w.hom)ᶜ
    let N := normalAxes n C.dim
    let t := crossingCoord D ι C
    let M' := fun p : OffOn E C.patch ↦ generalMeter m.commute m.character_unit N m.q (t p.val.val)
    (∀ p : OffOn E C.patch, D.w.pt (crossingOpen D ι C (t p.val.val)) = p.val.val ∧
      ∀ v, ‖M' p v‖ = m.meter (t p.val.val) (m.generalFrame (t p.val.val) v)) ∧
    ∃ hw : ∀ i, ZeroWeight M' (flatColumn i),
      (∀ z, ∀ hz : z ∈ C.patch,
        Function.Bijective (weightMap (fun i ↦ (hw i).near (C.open_patch.mem_nhds hz))) ∧
        ∀ v : OffOn E C.patch → Cn k, WeightNear M' z v ↔ ∃! a : Fin k → HolOs z,
          ∀ᶠ p in punctOn E z C.patch, (fun i ↦ (a i).rep p.val.val) = v p) ∧
      ∀ U : Set D.Z.ratPt, IsOpen U → ∀ jU : U ⊆ C.patch, ∀ v : OffOn E U → Cn k,
        ZeroWeight (restrictMetric jU M') v ↔
          ∃! g : U → Cn k, (∀ x, HolAt g x) ∧ g ∘ OffOn.base = v

omit [IsOpenImmersion j.hom] in
private theorem resolved_basis_of_equations
    (m : r.BoxMarking h e (crossingPlot D ι C) (normalAxes n C.dim) C.radius s)
    (hE : SNC D.Z.π (Set.range D.w.hom)ᶜ)
    (hoff : ∀ x ∈ C.patch, x.val.support ∉ (Set.range D.w.hom)ᶜ ↔ ∀ i, (C.e x).1 i ≠ 0)
    (he : ∀ x ∈ C.patch, ∃ b : Equation (Set.range D.w.hom)ᶜ x,
      ∀ z ∈ C.patch, b.radius z = ∏ i, ‖(C.e z).1 i‖) :
    r.GeneralResolvedWeight h D ι C e m := by
  unfold GeneralResolvedWeight
  intro E N t M'
  have hc := crossing_coord D ι C
  have ht (p : OffOn E C.patch) : t p.val.val ∈ sncBox N C.radius := by
    have ho := (hoff _ p.property).mp p.val.property
    intro i
    refine ⟨hc.2.2.2.1.mapsTo p.property i,?_⟩
    intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    simpa only [t,crossingCoord,Mixed.join,Fin.append_left] using ho j
  have hr (z) (hz : z ∈ C.patch) : ∃ b : Equation E z, ∀ x ∈ C.patch,
      b.radius x = ∏ i ∈ N, ‖t x i‖ := by
    obtain ⟨b,hb⟩ := he _ hz
    refine ⟨b,fun x hx ↦ ?_⟩
    rw [hb x hx,prod_normalAxes]
    simp only [t,crossingCoord,Mixed.join,Fin.append_left]
  obtain ⟨hw,hb⟩ := general_weight_basis m.commute m.character_unit hE C.open_patch m.horiz
    C.pos t hc.2.1 (fun _ hx ↦ hc.2.2.2.1.mapsTo hx) ht hr
  refine ⟨?_,hw,
    fun z hz ↦ ⟨hb z hz,weightNear_iff_unique_flat _ (hb z hz)⟩,
    fun _ hU jU ↦ zeroWeight_iff_unique_flat_on hE C.open_patch hw hb hU jU⟩
  intro p
  refine ⟨(hc.2.2.2.2.2 _ (ht p)).trans (crossing_inv D ι C p.property),?_⟩
  intro v
  simp only [M',N,norm_generalMeter,BoxMarking.meter,BoxMarking.generalFrame,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

/-- Arbitrarily small charts on the resolved sheet. All radii use the same patch;
there is no further test on the real returns. In the single-valued frame the
metric is the one measured on the sheet, the columns give a basis over each
analytic local ring, and restriction identifies holomorphic sections with the
zero-weight sections on every subopen. -/
theorem exists_resolved_general_weight_raw {W : Set D.Z.ratPt} (hW : W ∈ 𝓝 y) :
    let k := finrank ℂ E₀
    let a₀ : Cn k ≃ₗ[ℂ] E₀ := (finBasis ℂ E₀).equivFun.symm
    ∃ C : CrossingChart D.w D.boundary.J y (fun i ↦ (ι i).val), C.patch ⊆ W ∧
      (∀ x ∈ C.patch, ∃ b : Equation (Set.range D.w.hom)ᶜ x,
        ∀ z ∈ C.patch, b.radius z = ∏ i, ‖(C.e z).1 i‖) ∧
      (∃ w : Fin (n + C.dim) → D.Z.X.Raw,
        C.patch ⊆ Deng.BlockRead.logFrameLocus (Set.range D.w.hom)ᶜ w ∧
        (∀ z i, (C.e z).1 i = z.val.eval (w (i.castAdd C.dim))) ∧
        (∀ z l, (C.e z).2 l = z.val.eval (w (Fin.natAdd n l)))) ∧
      ∀ {δ : ℝ}, 0 < δ → δ < C.radius →
      let N := normalAxes n C.dim
      ∃ m : r.BoxMarking h a₀ (crossingPlot D ι C) N C.radius δ,
        (∀ i : Fin n, (ι i).val ∈ D.boundary.selected ↔ ∃ ψ : GeneralSNC.Character m.transition,
          0 < weight (ψ.val (i.castAdd C.dim)) ∨
            monodromyLog (unip m.commute ψ (i.castAdd C.dim)) ≠ 0) ∧
        (∀ z ∈ logBox N C.radius, m.generalFrame (logProjection N z) =
          (fullGauge m.commute m.character_unit N z).trans (r.markingToFibre a₀ (m.σ z))) ∧
        r.GeneralResolvedWeight h D ι C a₀ m := by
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
  obtain ⟨C',hsub,hoff,he,hraw⟩ := exists_raw_weight_crossingChart D.w hsnc hsup ι hW
  refine ⟨C',hsub,he,hraw,?_⟩
  intro δ hδ hδρ N
  obtain ⟨m⟩ := r.boxMarking_nonempty h a₀ (crossingPlot_hol D ι C') hδ hδρ
  exact ⟨m,r.crossing_weight_or_log h a₀ D ι C' m,fun _ hz ↦ m.generalFrame_down hz,
    r.resolved_basis_of_equations h D ι C' a₀ m hE hoff he⟩

theorem exists_resolved_general_weight_with_equations {W : Set D.Z.ratPt} (hW : W ∈ 𝓝 y) :
    let k := finrank ℂ E₀
    let a₀ : Cn k ≃ₗ[ℂ] E₀ := (finBasis ℂ E₀).equivFun.symm
    ∃ C : CrossingChart D.w D.boundary.J y (fun i ↦ (ι i).val), C.patch ⊆ W ∧
      (∀ x ∈ C.patch, ∃ b : Equation (Set.range D.w.hom)ᶜ x,
        ∀ z ∈ C.patch, b.radius z = ∏ i, ‖(C.e z).1 i‖) ∧
      ∀ {δ : ℝ}, 0 < δ → δ < C.radius →
      let N := normalAxes n C.dim
      ∃ m : r.BoxMarking h a₀ (crossingPlot D ι C) N C.radius δ,
        (∀ i : Fin n, (ι i).val ∈ D.boundary.selected ↔ ∃ ψ : GeneralSNC.Character m.transition,
          0 < weight (ψ.val (i.castAdd C.dim)) ∨
            monodromyLog (unip m.commute ψ (i.castAdd C.dim)) ≠ 0) ∧
        (∀ z ∈ logBox N C.radius, m.generalFrame (logProjection N z) =
          (fullGauge m.commute m.character_unit N z).trans (r.markingToFibre a₀ (m.σ z))) ∧
        r.GeneralResolvedWeight h D ι C a₀ m := by
  intro k a₀
  obtain ⟨C,hsub,he,_,hm⟩ := r.exists_resolved_general_weight_raw h D ι hW
  exact ⟨C,hsub,he,hm⟩

theorem exists_resolved_general_weight {W : Set D.Z.ratPt} (hW : W ∈ 𝓝 y) :
    let k := finrank ℂ E₀
    let a₀ : Cn k ≃ₗ[ℂ] E₀ := (finBasis ℂ E₀).equivFun.symm
    ∃ C : CrossingChart D.w D.boundary.J y (fun i ↦ (ι i).val), C.patch ⊆ W ∧
      ∀ {δ : ℝ}, 0 < δ → δ < C.radius →
      let N := normalAxes n C.dim
      ∃ m : r.BoxMarking h a₀ (crossingPlot D ι C) N C.radius δ,
        (∀ i : Fin n, (ι i).val ∈ D.boundary.selected ↔ ∃ ψ : GeneralSNC.Character m.transition,
          0 < weight (ψ.val (i.castAdd C.dim)) ∨
            monodromyLog (unip m.commute ψ (i.castAdd C.dim)) ≠ 0) ∧
        (∀ z ∈ logBox N C.radius, m.generalFrame (logProjection N z) =
          (fullGauge m.commute m.character_unit N z).trans (r.markingToFibre a₀ (m.σ z))) ∧
        r.GeneralResolvedWeight h D ι C a₀ m := by
  intro k a₀
  obtain ⟨C,hc,_,hm⟩ := r.exists_resolved_general_weight_with_equations h D ι hW
  exact ⟨C,hc,hm⟩

end SelectedFrame.Restriction
end Positive.Active
end

#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.splitting
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.real_splitting
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.based_real_family
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.horizontal_spectrum
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.weight_turn
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.unip_nil
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.log_commute
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.fullGauge_step
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.fullGauge_analytic
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.nontrivial_iff
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.weighted_bound
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.subpolar_bound
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.generalGauge_extension
#print axioms Positive.Active.Higgs.Plucker.GeneralSNC.general_weight_basis
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.transition_unit
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.real_joint_splitting
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.generalFrame_down
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.generalFrame_analytic
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.generalFrame_bound
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.generalFrame_character_bound
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.generalZeroWeight_iff
#print axioms Positive.Active.SelectedFrame.Restriction.crossing_intertwiner
#print axioms Positive.Active.SelectedFrame.Restriction.crossing_real_spectrum
#print axioms Positive.Active.SelectedFrame.Restriction.crossing_weight_or_log
#print axioms Positive.Active.SelectedFrame.Restriction.exists_resolved_general_weight

#print axioms Positive.Active.SelectedFrame.Restriction.exists_resolved_general_weight_with_equations

#print axioms Positive.Active.SelectedFrame.Restriction.exists_resolved_general_weight_raw
