import MatchLower
import Ready
import PairCycle

namespace Q404
open Real Finset
open scoped Classical

def Joinable (N m k J t : ℕ) (A : Fin m → Fin m → ℝ) : Prop :=
  ∀ G : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)),
  (∀ p ∈ G, (∀ i, A (p.1 i) i = 1) ∧ (∀ i, A (p.2 i) i = 1) ∧
    ¬ ShortPacked (p.1⁻¹ * p.2) J k) → G.card ≤ Guy.A N * (N+1)^t

theorem feasible_log {N m k J r t : ℕ} (A : Fin m → Fin m → ℝ) (c D δ : ℝ)
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (hc : 0 < c) (hc' : c < 1/4)
    (hD : 0 < D) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hm : ∑ i, ∑ j, A i j = m * D) (hm' : 0 < m)
    (hr : ∀ i, |(∑ j, A i j)-D| ≤ δ*(c/100)*D)
    (hs : ∀ j, |(∑ i, A i j)-D| ≤ δ*(c/100)*D)
    (hexp : ∀ X Y : Finset (Fin m), m ≤ X.card + Y.card →
      c*D*(min X.card Y.card : ℕ) ≤ ∑ i ∈ X, ∑ j ∈ Y, A i j)
    (hrp : 0 < r) (hrD : 8*(r:ℝ) ≤ D) (hkD : 8*(↑(k*J : ℕ):ℝ)≤D)
    (hnum : 4 * (exp (((↑(k*J : ℕ):ℝ)^2+m*(1+log r))/r) *
      ((J:ℝ) * (m*(2/D))) ^ k) ≤ k.factorial)
    (hj : Joinable N m k J t A) :
    2 * (m:ℝ) * (log D - 1) - (2*(m*δ^2+m*(1+log r)/r) +
      (t:ℝ)*log ((N:ℝ)+1) + log 16) ≤ log (Guy.A N) := by
  obtain ⟨P,hP,hsub,hcap,hmax,hL,hB⟩ := weights_ready A c D δ ha hc hc' hD hδ hδ'
    hm hr hs hexp hrp hrD hkD
  have hdm : D ≤ m := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
    rw [← hm]
    simpa using (sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => show A i j ≤ 1 by
        rcases ha i j with h|h <;> simp [h])
  have hmr : k*J + r ≤ m := by
    have : (↑(k*J : ℕ):ℝ) + r ≤ m := by linarith
    exact_mod_cast this
  have hg := conditional_good P hP hrp hmr hcap hmax hnum
  have hp := (mem_doublyStochastic_iff_sum.mp hP).1
  apply lower_from_matchings P (fun σ τ => ¬ ShortPacked (σ⁻¹ * τ) J k) D _ _ hp hB hL hg
  rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have valid (σ : Equiv.Perm (Fin m)) (h : 0 < ∏ i, P (σ i) i) (i : Fin m) :
      A (σ i) i = 1 := by
    apply hsub
    exact lt_of_le_of_ne (hp _ _) fun he => h.ne
      (prod_eq_zero (f := fun j => P (σ j) j) (mem_univ i) he.symm).symm
  norm_cast
  apply hj
  intro p h
  obtain ⟨-,he,h1,h2⟩ := mem_filter.mp h
  exact ⟨valid p.1 h1,valid p.2 h2,he⟩
end Q404

