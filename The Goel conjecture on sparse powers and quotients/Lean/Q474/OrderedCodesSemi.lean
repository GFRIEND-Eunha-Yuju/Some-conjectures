import Q474.OrderedCodes
import Q474.Geometry.EffectiveGraph

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective

namespace Q474
noncomputable section
set_option synthInstance.maxSize 3000

theorem effective_finProdFinEquiv_symm :
    Can (INPUT (m u : ℕ) (i : Fin (m * u)),
      getE (finProdFinEquiv.symm i : Fin m × Fin u)) := by
  eff_intro m u i
  have h₁ : i.val / u < m := (finProdFinEquiv.symm i : Fin m × Fin u).1.isLt
  have h₂ : i.val % u < u := (finProdFinEquiv.symm i : Fin m × Fin u).2.isLt
  eff_change getE ((⟨i.val / u,h₁⟩,⟨i.val % u,h₂⟩) : Fin m × Fin u)
  eff

attribute [local effect] effective_finProdFinEquiv_symm Geometry.effective_graph_polynomial

set_option maxHeartbeats 2200000 in
theorem semi_orderedCodes :
    Can (EFIELD K, INPUT (a : K) (d n m l u : ℕ)
      (b : Fin n → MvPolynomial (Fin l) K) (c : Fin m → MvPolynomial (Fin l) K)
      (w : Fin u → MvPolynomial (Fin l) K) (h v : HeightCode),
      semi (orderedCodes a d b c w h v)) := by
  eff_intro' K a d n m l u b c w h v
  eff_have : INPUT i : Fin (m * u), getE (finProdFinEquiv.symm i : Fin m × Fin u)
  · eff_intro i
    eff_apply effective_finProdFinEquiv_symm m u i <;> eff
  eff_have : getE (List.ofFn (fun i : Fin (m*u) =>
      c (finProdFinEquiv.symm i).1 ^ d * w (finProdFinEquiv.symm i).2))
  · eff
  unfold orderedCodes Recipe.literal
  eff

end
end Q474
