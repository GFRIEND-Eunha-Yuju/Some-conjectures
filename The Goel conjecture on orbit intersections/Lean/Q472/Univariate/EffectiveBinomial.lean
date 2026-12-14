import Q472.Univariate.Binomial
import Q472.Univariate.EffectiveOps

/-!
Convert a rational binomial orbit into ascending coefficient lists for
substitution in the mixed-orbit residual. This conversion needs no
independence hypothesis on the chain and also covers constant orbits.
-/

namespace Q472.Univariate.EffectiveBinomial

open EffectiveSeries

private def falling : ℕ → List ℚ
  | 0 => [1]
  | k + 1 => coeffMul [-(k : ℚ), 1] (falling k)

private theorem eval_falling (k : ℕ) (t : ℚ) :
    evalPoly (falling k) t = ∏ i ∈ Finset.range k, (t - (i : ℚ)) := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling, evalPoly_coeffMul, ih, Finset.prod_range_succ]
    simp only [evalPoly_cons, evalPoly_nil]
    ring

private def coeffSum : (n : ℕ) → (Fin n → List ℚ) → List ℚ
  | 0, _ => []
  | n + 1, p => coeffAdd (p 0) (coeffSum n (fun k => p k.succ))

private theorem eval_coeffSum (n : ℕ) (p : Fin n → List ℚ) (t : ℚ) :
    evalPoly (coeffSum n p) t = ∑ k, evalPoly (p k) t := by
  induction n with
  | zero => simp [coeffSum]
  | succ n ih =>
    rw [coeffSum, evalPoly_coeffAdd, ih, Fin.sum_univ_succ]

variable {D r : ℕ} (v : Fin (D + 1) → Fin r → ℚ) (j : Fin r)

def coeffs : List ℚ :=
  coeffSum (D + 1) fun k =>
    coeffScale (v k j / (k.val.factorial : ℚ)) (falling k.val)

theorem eval_coeffs (t : ℚ) :
    EffectiveSeries.evalPoly (coeffs v j) t = Binomial.eval v t j := by
  rw [coeffs, eval_coeffSum, Binomial.eval]
  apply Finset.sum_congr rfl
  intro k _
  rw [evalPoly_coeffScale, eval_falling]
  ring

end Q472.Univariate.EffectiveBinomial
