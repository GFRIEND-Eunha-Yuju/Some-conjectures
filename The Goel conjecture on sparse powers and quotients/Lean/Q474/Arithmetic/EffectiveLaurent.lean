import Q474.Arithmetic.EffectiveDvd
import Q474.Arithmetic.LaurentDvd

/-! An algorithm on polynomial representatives. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem effective_laurent_dvd :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [Fintype ι] [ERep ι] [ERep K]
      (Γ : Type*) [CommGroup Γ] (B : Module.Basis ι ℤ (Additive Γ)),
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (s : List ι) (G F : MvPolynomial (Option (Bool × ι)) K),
      ALL (_ : ∀ i, i ∈ s),
      getE (laurentEval (fun i => (B i).toMul) G ∣ laurentEval (fun i => (B i).toMul) F)) := by
  eff_intro' ι K Γ B s G F hs
  rw [laurent_dvd_list B s hs]
  unfold laurentRelation
  eff_apply Relations.mem_mvPoly <;> eff

end
end Q474.Arithmetic
