import GenusTensorMargin40

/-! # Corrected tensor words with logarithmic loss only on active axes -/
noncomputable section
open Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Positive.Active
open HodgeAdapter Deng Higgs.Plucker Deng.GradeDet PolyDisc
open Higgs.Plucker.GeneralSNC Higgs.Plucker.BaseGauge
namespace Deng.BoundaryMetric
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {η ι : Type} [Fintype η] [Fintype ι] [DecidableEq ι]
    {n : ℕ} {X : Type} {l : Filter X} {S : Finset ℤ} {r : ↥S → ℕ}

/-- The forward bound keeps only active logarithms. Rounding and the inverse
radius use all boundary axes, including those without logarithmic loss. -/
theorem rounded_active_estimates (A : Finset (Fin n)) (O : Finset (Fin n)) (t : X → Cn n)
    (ht : ∀ᶠ x in l, t x ∈ sncSubbox A 1) (Q : X → Flag M)
    (χ : (Σ p, Fin (r p)) → Fin n → ℂ) (e : ∀ p : ↥S, Fin (r p) → X → V)
    (h : ∀ p, ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ᶠ x in l,
      (∀ i, e p i x ∈ (Q x).grade p.val) ∧
      (∀ i, hodgeNorm (Q x) (e p i x) ≤ C * logs (A \ O) (t x) ^ d * mass A (χ ⟨p,i⟩) (t x)) ∧
      ∀ (u : Cn (r p)) j, mass A (χ ⟨p,j⟩) (t x) * ‖u j‖ ≤
        C * logs (A \ O) (t x) ^ d * hodgeNorm (Q x) (∑ i, u i • e p i x))
    (w : η ↪ (ι → Σ p, Fin (r p))) :
    ∃ (D : ℝ) (d : ℕ) (B α : ℝ), 0 < D ∧ 0 < B ∧ α < 1 ∧ ∀ᶠ x in l,
      let v := fun j ↦ wordTwist A χ w (t x) j • PiTensorProduct.tprod ℂ
        (fun i ↦ e (w j i).1 (w j i).2 x)
      (∀ j, tensorHodgeNorm (Q x) (v j) ≤ D * logs (A \ O) (t x) ^ d) ∧
      ∀ u : η → ℂ, ‖u‖ ≤ B * (∏ i ∈ A, ‖t x i‖) ^ (-α) *
        tensorHodgeNorm (Q x) (∑ j, u j • v j) := by
  choose C d hc hs using h
  let L := 1 + ∑ p, C p
  let k := ∑ p, d p
  let N := Fintype.card ι
  have hL : 0 < L := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ ↦ (hc p).le)
  obtain ⟨b,_,hb,hb'⟩ := rounded_word_bounds (M := M) A χ w
  obtain ⟨B,α,hB,hα,hm⟩ := log_margin A ht hb (pow_pos hL N) (k*N)
  refine ⟨L^N,k*N,B,α,pow_pos hL N,hB,hα,?_⟩
  filter_upwards [ht,hm,eventually_all.mpr hs] with x hx hmx hxs
  let K := L * logs (A \ O) (t x) ^ k
  have hK : 0 ≤ K := mul_nonneg hL.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) _)
  have hle (p : ↥S) : C p * logs (A \ O) (t x) ^ d p ≤ K := by
    have h₁ : C p ≤ L := (Finset.single_le_sum (fun p _ ↦ (hc p).le) (Finset.mem_univ p)).trans
      (le_add_of_nonneg_left zero_le_one)
    have h₂ : d p ≤ k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
    exact mul_le_mul h₁ (pow_le_pow_right₀ (one_le_logs _ _) h₂)
      (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) _) hL.le
  have hlow := sigma_inverse (r := r) (Q x) (fun p i ↦ e p i x) (fun p ↦ (hxs p).1)
    (fun p i ↦ mass A (χ ⟨p,i⟩) (t x)) hK (fun p u j ↦ ((hxs p).2.2 u j).trans
      (mul_le_mul_of_nonneg_right (hle p) (Real.sqrt_nonneg _)))
  have est := hb' (t x) (fun i hi ↦ (hx i).2 hi) (fun i _ ↦ (hx i).1) (Q x)
    (fun a ↦ e a.1 a.2 x) K hK (fun a ↦ ((hxs a.1).2.1 a.2).trans
      (mul_le_mul_of_nonneg_right (hle a.1) (mass_nonneg _ _ _))) hlow
  have he : K ^ Fintype.card ι = L ^ N * logs (A \ O) (t x) ^ (k*N) := by
    unfold K N
    rw [mul_pow,pow_mul]
  rw [he] at est
  -- Enlarge the logarithmic factor only on the inverse side.
  have hlogs : logs (A \ O) (t x) ≤ logs A (t x) := by
    calc
      _ ≤ logs (A \ (A \ O)) (t x) * logs (A \ O) (t x) :=
        le_mul_of_one_le_left (zero_le_one.trans (one_le_logs _ _)) (one_le_logs _ _)
      _ = _ := Finset.prod_sdiff (f := fun i ↦ 1 + |Real.log ‖t x i‖|)
        (show A \ O ⊆ A from Finset.sdiff_subset)
  have hactive : L ^ N * logs (A \ O) (t x) ^ (k*N) / (∏ i ∈ A, ‖t x i‖) ^ b ≤
      B * (∏ i ∈ A, ‖t x i‖) ^ (-α) := by
    refine le_trans (div_le_div_of_nonneg_right ?_
      (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _)) hmx
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_logs _ _)) hlogs _) (pow_nonneg hL.le _)
  exact ⟨est.1,fun u ↦ (est.2 u).trans (mul_le_mul_of_nonneg_right hactive (norm_nonneg _))⟩

end Deng.BoundaryMetric
end Positive.Active
