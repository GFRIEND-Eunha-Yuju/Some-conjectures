import Q474.Arithmetic.EffectiveLaurent
import Q474.Arithmetic.MultiplierBound
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective MonoidAlgebra
noncomputable section

theorem prescribed_ideal_test {K Γ ι : Type*} [Field K] [CommGroup Γ] [UniqueProds Γ]
    [Fintype ι] (B : Module.Basis ι ℤ (Additive Γ))
    (s : List ι) (hs : ∀ i, i ∈ s)
    (G F Q : MvPolynomial (Option (Bool × ι)) K) (N : ℕ)
    (D J : MonoidAlgebra (Polynomial K) Γ) (c q : Polynomial K)
    (hc : c ≠ 0) (hN : N = max 1 c.natDegree)
    (hG : laurentEval (fun i => (B i).toMul) G = single 1 c * D)
    (hF : laurentEval (fun i => (B i).toMul) F = D * J)
    (hq : laurentEval (fun i => (B i).toMul) Q = single 1 q)
    (hD : D ≠ 0) :
    (∃ n : ℕ, 0 < n ∧ ∃ H : MonoidAlgebra (Polynomial K) Γ,
      single 1 (q ^ n) * laurentEval (fun i => (B i).toMul) F =
        laurentEval (fun i => (B i).toMul) G * H) ↔
      Q ^ N * F ∈ Ideal.span {x | x ∈ G :: s.map (laurentRelation K)} := by
  rw [prescribed_identity_test _ _ D J c q hc hG hF hD, ← laurent_dvd_list B s hs,
    map_mul, map_pow, hq, single_pow, one_pow, hN]
  rfl

theorem effective_prescribed_multiplier :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [Fintype ι] [ERep ι] [ERep K]
      (Γ : Type*) [CommGroup Γ] [UniqueProds Γ] (B : Module.Basis ι ℤ (Additive Γ)),
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (s : List ι) (G F Q : MvPolynomial (Option (Bool × ι)) K) (N : ℕ),
      ALL (_ : ∀ i, i ∈ s) (D J : MonoidAlgebra (Polynomial K) Γ) (c q : Polynomial K)
        (_ : c ≠ 0) (_ : N = max 1 c.natDegree)
        (_ : laurentEval (fun i => (B i).toMul) G = single 1 c * D)
        (_ : laurentEval (fun i => (B i).toMul) F = D * J)
        (_ : laurentEval (fun i => (B i).toMul) Q = single 1 q)
        (_ : D ≠ 0),
      getE (∃ n : ℕ, 0 < n ∧ ∃ H : MonoidAlgebra (Polynomial K) Γ,
        single 1 (q ^ n) * laurentEval (fun i => (B i).toMul) F =
          laurentEval (fun i => (B i).toMul) G * H)) := by
  eff_intro' ι K Γ B s G F Q N hs D J c q hc hN hG hF hq hD
  rw [prescribed_ideal_test B s hs G F Q N D J c q hc hN hG hF hq hD]
  unfold laurentRelation
  eff_apply Relations.mem_mvPoly <;> eff

end
end Q474.Arithmetic
