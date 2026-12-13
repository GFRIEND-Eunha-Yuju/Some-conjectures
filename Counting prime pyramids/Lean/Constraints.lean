import Feasible
import Numerics
import Passage
import UpperAsymp
import UpperBulkBase
import WeightsError

namespace Q404
open Filter Real Finset PrimeRows Asymptotics
noncomputable section
def kernel (n : ℕ) (i j : Fin (bulk n)) : ℝ := adj n i j
def Cuts (n : ℕ) (c : ℝ) : Prop :=
  ∀ X Y : Finset (Fin (bulk n)), bulk n ≤ X.card + Y.card →
    c * avg n * (min X.card Y.card : ℕ) ≤ ∑ i ∈ X, ∑ j ∈ Y, kernel n i j
def CanJoin (n : ℕ) : Prop :=
  let k := ⌊log n ^ 12⌋₊
  let J := ⌊log n ^ 9⌋₊
  Joinable n (bulk n) k J (2*(2*reserve n+k+bulk n/J+2)) (kernel n)

theorem from_constraints (c K : ℝ) (hc : 0 < c) (hc' : c < 1/4) (hK : 0 < K)
    (hfull : (fun n : ℕ => Guy.D n - n / log n * (1 + (3/2-2*log 2)/log n))
      =O[atTop] (fun n => (n:ℝ)/log n^3))
    (hM : (fun n : ℕ => (bulk n : ℝ) - (n : ℝ)/2) =O[atTop] (fun n => (n : ℝ) / log n ^ 4))
    (hD : (fun n : ℕ => avg n - n / log n * (1 + (3/2-2*log 2)/log n))
      =O[atTop] (fun n => (n:ℝ)/log n^3))
    (hl : ∀ᶠ n : ℕ in atTop, (n:ℝ)/(2*log n) < avg n)
    (hu : ∀ n : ℕ, avg n ≤ n)
    (hr : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (bulk n),
      |(∑ j, (adj n i j : ℝ)) - avg n| ≤ K / log n * (c/100) * avg n ∧
      |(∑ j, (adj n j i : ℝ)) - avg n| ≤ K / log n * (c/100) * avg n)
    (hx : ∀ᶠ n in atTop, Cuts n c) (hj : ∀ᶠ n in atTop, CanJoin n) :
    Expansion Guy.A ∧ ∀ᶠ n in atTop, 0 < Guy.A n := by
  obtain ⟨C,_,herr⟩ := weights_error K hK
  have h : ∀ᶠ n : ℕ in atTop,
      2 * (bulk n:ℝ) * (log (avg n) - 1) - C * scale n ≤ log (Guy.A n) := by
    filter_upwards [hl,hr,hx,hj,herr,numerics,eventually_gt_atTop 1]
      with n hn hw hcut hjoin he hnum h1
    have hlog := log_pos (show (1:ℝ) < n by exact_mod_cast h1)
    obtain ⟨_,_,hm,hδ,he'⟩ := he
    have hm' : 0 < bulk n := hm
    obtain ⟨hrp,hrD,hkD,hrerr,hnum'⟩ :=
      hnum (bulk n) (avg n) (by unfold bulk; omega) hn (hu n)
    have hav : ∑ i, ∑ j, kernel n i j = bulk n * avg n := by
      unfold avg kernel
      rw [mul_div_cancel₀ _ (by positivity : (bulk n:ℝ) ≠ 0)]
    have ha : ∀ i j, kernel n i j = 0 ∨ kernel n i j = 1 := by
      intro i j
      unfold kernel adj
      split <;> simp
    have hh := feasible_log (kernel n) c (avg n) (K/log n) ha hc hc'
      (lt_of_le_of_lt (by positivity) hn) (by positivity) hδ hav hm'
      (fun i => (hw i).1) (fun j => (hw j).2) hcut hrp hrD hkD hnum' hjoin
    exact le_trans (sub_le_sub_left (he' _ hrerr) _) hh
  obtain ⟨⟨L,hL⟩,hpos⟩ := passage (M := fun n => bulk n) (D := avg) (A := Guy.A) hM hD h
  obtain ⟨U,hU⟩ := Guy.upper_asymp hfull
  refine ⟨Asymptotics.IsBigO.of_bound (max L U) ?_,hpos⟩
  filter_upwards [hL,hU] with n h₁ h₂
  change ‖log (Guy.A n) - principal n‖ ≤ max L U * ‖scale n‖
  have hs : 0 ≤ scale n := by unfold scale; positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hs, abs_le]
  change log (Guy.A n) ≤ principal n + U * scale n at h₂
  constructor
  · linarith [mul_le_mul_of_nonneg_right (le_max_left L U) hs]
  · linarith [mul_le_mul_of_nonneg_right (le_max_right L U) hs]
end
end Q404
