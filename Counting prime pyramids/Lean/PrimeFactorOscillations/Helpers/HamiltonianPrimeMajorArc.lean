/-
Copyright (c) 2026 Prime Factor Oscillations contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prime Factor Oscillations contributors
-/
import PrimeFactorOscillations.Helpers.LPFGridPhaseBase
import PrimeFactorOscillations.Mathlib.Analysis.Complex.AbelBound
namespace PrimeFactorOscillations.LPF
theorem norm_sum_range_mul_le_of_variation
    (w f : Nat -> Complex) (N : Nat) (M : Real)
    (hPrefix : forall n, n <= N -> norm (Finset.sum (Finset.range n) f) <= M) :
    norm (Finset.sum (Finset.range N) (fun i => w i * f i)) <=
      (norm (w (N - 1)) + Finset.sum (Finset.range (N - 1))
        (fun i => norm (w (i + 1) - w i))) * M := by
  have hM : 0 <= M := by simpa using hPrefix 0 (Nat.zero_le N)
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero, Nat.zero_sub, add_zero]
    exact mul_nonneg (norm_nonneg _) hM
  | succ n =>
    have hLast : norm (w n * Finset.sum (Finset.range (n + 1)) f) <= norm (w n) * M := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hPrefix (n + 1) le_rfl) (norm_nonneg _)
    have hTerm (i : Nat) (hi : Membership.mem (Finset.range n) i) :
        norm ((w (i + 1) - w i) * Finset.sum (Finset.range (i + 1)) f) <=
          norm (w (i + 1) - w i) * M := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hPrefix (i + 1) ((Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans (Nat.le_succ n)))
        (norm_nonneg _)
    change norm (Finset.sum (Finset.range (n + 1))
      (fun i => HSMul.hSMul (w i) (f i))) <= _
    rw [Finset.sum_range_by_parts]
    simp only [Nat.add_sub_cancel, smul_eq_mul]
    calc
      _ <= norm (w n * Finset.sum (Finset.range (n + 1)) f) +
          norm (Finset.sum (Finset.range n)
            (fun i => (w (i + 1) - w i) * Finset.sum (Finset.range (i + 1)) f)) :=
        norm_sub_le _ _
      _ <= norm (w n) * M + Finset.sum (Finset.range n)
          (fun i => norm (w (i + 1) - w i) * M) :=
        add_le_add hLast ((norm_sum_le _ _).trans (Finset.sum_le_sum hTerm))
      _ = _ := by rw [<- Finset.sum_mul]; ring

theorem norm_sum_range_phase_mul_le
    (f : Nat -> Complex) (a N : Nat) (beta M : Real) (hBeta : abs beta <= 1)
    (hPrefix : forall n, n <= N -> norm (Finset.sum (Finset.range n) f) <= M) :
    norm (Finset.sum (Finset.range N) (fun i => lpfPhase beta (a + i) * f i)) <=
      (1 + 2 * (N : Real) * abs beta) * M := by
  have hM : 0 <= M := by simpa using hPrefix 0 (Nat.zero_le N)
  have h := norm_sum_range_mul_le_of_variation (fun i => lpfPhase beta (a + i)) f N M hPrefix
  simp only [norm_lpfPhase] at h
  have hTerm (i : Nat) :
      norm (lpfPhase beta (a + (i + 1)) - lpfPhase beta (a + i)) <= 2 * abs beta := by
    simpa only [Nat.add_assoc] using norm_lpfPhase_succ_sub_le beta (a + i) hBeta
  have hSum := Finset.sum_le_sum
    (fun i (_ : Membership.mem (Finset.range (N - 1)) i) => hTerm i)
  have hCard : ((N - 1 : Nat) : Real) <= (N : Real) := by exact_mod_cast Nat.sub_le N 1
  have hVar : Finset.sum (Finset.range (N - 1)) (fun i =>
      norm (lpfPhase beta (a + (i + 1)) - lpfPhase beta (a + i))) <=
        2 * (N : Real) * abs beta := by
    calc
      _ <= Finset.sum (Finset.range (N - 1)) (fun _ => 2 * abs beta) := hSum
      _ = ((N - 1 : Nat) : Real) * (2 * abs beta) := by simp
      _ <= (N : Real) * (2 * abs beta) :=
        mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = _ := by ring
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl 1) hVar) hM)
private theorem sum_range_primeWeight_eq_Icc {q : Nat} [NeZero q]
    (g : ZMod q -> Complex) (x : Nat) :
    Finset.sum (Finset.range x) (fun n => (ArithmeticFunction.vonMangoldt (n + 1) : Complex) *
      g ((n + 1 : Nat) : ZMod q)) =
      Finset.sum (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex) *
        g (n : ZMod q)) := by
  apply Finset.sum_bij (fun n _ => n + 1)
  . intro n hn
    simp only [Finset.mem_range] at hn
    exact Finset.mem_Icc.mpr (And.intro (by omega) (by omega))
  . intro n hn m hm hEq
    omega
  . intro n hn
    have h := Finset.mem_Icc.mp hn
    refine Exists.intro (n - 1) (Exists.intro ?_ ?_)
    . exact Finset.mem_range.mpr (by omega)
    . omega
  . intro n hn
    rfl

theorem lpfGridRadians_le_major_cap {N : Nat} [NeZero N] (M P : Nat) (k : Int)
    (hM : 0 < M) (hDiv : Dvd.dvd M N)
    (hk : Membership.mem (Finset.Icc (-(((N / M) * P : Nat) : Int))
      (((N / M) * P : Nat) : Int)) k) :
    abs (lpfGridRadians N k) <= 8 * (P : Real) / (M : Real) := by
  have hNr : (0 : Real) < (N : Real) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hMr : (0 : Real) < (M : Real) := by exact_mod_cast hM
  have hKI : abs k <= (((N / M) * P : Nat) : Int) := abs_le.mpr (Finset.mem_Icc.mp hk)
  have hKR : abs (k : Real) <= (((N / M) * P : Nat) : Real) := by
    have h : ((abs k : Int) : Real) <= (((((N / M) * P : Nat) : Int) : Real)) :=
      Int.cast_le.mpr hKI
    simpa only [Int.cast_abs, Int.cast_natCast] using h
  have hD : ((N / M : Nat) : Real) * (M : Real) = (N : Real) := by
    exact_mod_cast Nat.div_mul_cancel hDiv
  have hPi : 2 * Real.pi <= (8 : Real) := by linarith [Real.pi_lt_four]
  have hPi0 : 0 <= 2 * Real.pi := by linarith [Real.pi_pos]
  unfold lpfGridRadians
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : Real) < 2),
    abs_of_pos Real.pi_pos, abs_of_pos hNr]
  calc
    _ <= 2 * Real.pi * (((N / M) * P : Nat) : Real) / (N : Real) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKR hPi0) hNr.le
    _ <= 8 * (((N / M) * P : Nat) : Real) / (N : Real) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPi (Nat.cast_nonneg _)) hNr.le
    _ = _ := by
      push_cast
      field_simp
      nlinarith [hD]

def MajorPrefix (M Q : ℕ) : Prop :=
  ∀ {q : ℕ} [NeZero q], q ≤ Q → ∀ (g : ZMod q → ℂ), (∀ z, ‖g z‖ ≤ 1) →
    ∀ x : ℕ, x ≤ M → ‖(∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * g (n : ZMod q)) -
    (x:ℂ)/(q.totient:ℂ)* unitFourierCoefficient g 1‖ ≤ (M:ℝ)/(Q:ℝ)^4
theorem hamiltonian_prime_prefix_major {N : Nat} [NeZero N]
    {q : Nat} [NeZero q] (a : Units (ZMod q))
    (M Q T : Nat) (k : Int)
    (hM : 65536 <= M) (hQ : 0 < Q) (hQM : Q <= M) (hT : 0 < T) (hEight : 8 * T <= M)
    (hDivM : Dvd.dvd M N) (hDivQ : Dvd.dvd q N) (hqQ : q <= Q)
    (hk : Membership.mem (Finset.Icc (-(((N / M) * T : Nat) : Int))
      (((N / M) * T : Nat) : Int)) k) (hSW : MajorPrefix M Q) :
    norm (lpfGridIntervalWeight N 0 M (lpfRationalGridPoint N q (a : ZMod q).val k) -
      lpfRationalCoefficient q * lpfGridIntervalKernel N 0 M k) <=
      65536 * (Real.log 65536 + 1) +
        67108864 * (T : Real) * Real.sqrt (Q : Real) * ((M:Real) / (Q:Real)^4) *
          (1 + Real.log (M : Real)) ^ 2 := by
  let f (i : ℕ) := (ArithmeticFunction.vonMangoldt (i+1) : ℂ) * lpfResiduePhase a (↑(i+1 : ℕ)) - lpfRationalCoefficient q
  have hh (x : ℕ) (hx : x ≤ M) : ‖∑ i ∈ Finset.range x, f i‖ ≤ (M:ℝ)/(Q:ℝ)^4 := by
    have h := hSW hqQ (lpfResiduePhase a) (fun z => (norm_lpfResiduePhase a z).le) x hx
    rw [unitFourierCoefficient_lpfResiduePhase] at h
    unfold f
    rw [Finset.sum_sub_distrib, sum_range_primeWeight_eq_Icc, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, lpfRationalCoefficient, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact h
  have hM' : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hβ := lpfGridRadians_le_major_cap M T k (by omega) hDivM hk
  have ht : 8*(T:ℝ) ≤ M := by exact_mod_cast hEight
  have hb := norm_sum_range_phase_mul_le f 1 M (lpfGridRadians N k) _
    (hβ.trans ((div_le_one hM').mpr ht)) hh
  have he : lpfGridIntervalWeight N 0 M (lpfRationalGridPoint N q (a : ZMod q).val k) -
      lpfRationalCoefficient q * lpfGridIntervalKernel N 0 M k =
      ∑ i ∈ Finset.range M, lpfPhase (lpfGridRadians N k) (1+i) * f i := by
    unfold lpfGridIntervalWeight lpfGridIntervalKernel
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lpfRationalGridPoint_phase a hDivQ, lpfGrid_character_phase, ← lpfResiduePhase_mul_lpfPhase]
    unfold f
    rw [Nat.add_comm i 1, Nat.zero_add]
    ring
  rw [he]
  apply hb.trans
  apply le_add_of_nonneg_of_le (by positivity)
  have ht1 : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hq1 : 1 ≤ Real.sqrt (Q:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hQ)
  have hl : 1 ≤ (1 + Real.log M)^2 :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))))
  have hm : 1+2*(M:ℝ)*|lpfGridRadians N k| ≤ 67108864 * T := by
    nlinarith [(le_div_iff₀ hM').mp hβ]
  calc
    _ ≤ 67108864 * (T:ℝ) * 1 * ((M:ℝ)/(Q:ℝ)^4) * 1 := by
      simp only [mul_one]; exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := by gcongr
end PrimeFactorOscillations.LPF
