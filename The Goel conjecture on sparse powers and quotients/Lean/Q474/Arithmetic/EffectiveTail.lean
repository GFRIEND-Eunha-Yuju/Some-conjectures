import Q474.Arithmetic.EffectiveLaurent
import Q474.Arithmetic.EffectiveWitness

namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective MonoidAlgebra
noncomputable section

theorem effective_quotient_tail :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [CharZero K] [Fintype ι] [ERep ι] [ERep K]
      (Γ : Type*) [CommGroup Γ] (B : Module.Basis ι ℤ (Additive Γ))
      (χ : Γ →* Kˣ) (_ : Function.Injective χ),
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (s : List ι) (D F : MvPolynomial (Option (Bool × ι)) K),
      ALL (_ : ∀ i, i ∈ s) (G : MonoidAlgebra (Polynomial K) Γ)
        (c : Polynomial K) (_ : c ≠ 0)
        (_ : G = single 1 c * laurentEval (fun i => (B i).toMul) D) (M : ℕ),
      getE (∃ H : MonoidAlgebra (Polynomial K) Kˣ, ∀ m : ℕ, M ≤ m →
        c.eval (m : K) * recurrenceEval ((Units.coeHom K).comp χ) m
          (laurentEval (fun i => (B i).toMul) F) =
        recurrenceEval ((Units.coeHom K).comp χ) m G * recurrenceEval (Units.coeHom K) m H)) := by
  eff_intro' ι K Γ B χ hχ s D F hs G c hc hG M
  rw [quotient_ideal_iff B s hs χ hχ F D G c hc hG M]
  unfold laurentRelation
  eff_apply Relations.mem_mvPoly <;> eff

theorem effective_laurent_quotient :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [Fintype ι] [ERep ι] [ERep K]
      (Γ : Type*) [CommGroup Γ] (B : Module.Basis ι ℤ (Additive Γ)),
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate ι ⟶ₑ enumerate K ⟶ₑ
      INPUT (s : List ι) (D F : MvPolynomial (Option (Bool × ι)) K),
      ALL (_ : ∀ i, i ∈ s)
        (_ : laurentEval (fun i => (B i).toMul) D ∣ laurentEval (fun i => (B i).toMul) F),
      FIND H : MvPolynomial (Option (Bool × ι)) K,
        laurentEval (fun i => (B i).toMul) F =
          laurentEval (fun i => (B i).toMul) D * laurentEval (fun i => (B i).toMul) H) := by
  eff_intro' ι K Γ B s D F hs hd
  have hk : RingHom.ker (laurentEval (K := K) (fun i => (B i).toMul)) =
      Ideal.span {x | x ∈ s.map (laurentRelation K)} := by
    rw [laurentEval_ker, laurentIdeal]
    apply congrArg Ideal.span
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_map, hs, true_and]
  eff_search
  · obtain ⟨y, hy⟩ := hd
    obtain ⟨H, hH⟩ := laurentEval_surjective_basis K B y
    exact ⟨H, by rw [hH, hy]⟩
  · eff_change enumerate (AddMonoidAlgebra K ((Option (Bool × ι)) →₀ ℕ))
    eff
  · eff_intro H
    rw [← presented_witness_iff _ _ hk D F H]
    unfold laurentRelation
    eff_apply can_semi_of_decide
    eff_apply Relations.mem_mvPoly <;> eff

end
end Q474.Arithmetic
