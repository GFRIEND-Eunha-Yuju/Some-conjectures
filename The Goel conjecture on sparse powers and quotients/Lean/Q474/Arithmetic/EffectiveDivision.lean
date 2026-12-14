import Q474.Arithmetic.EffectiveTail
import Q474.Arithmetic.EffectivePower

/-! A single division algorithm, including the negative branch. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
noncomputable section

def divisionAnswer {ι K R : Type*} [Field K] [CommRing R]
    (φ : MvPolynomial ι K →+* R) (G F : MvPolynomial ι K)
    (answer : Option (MvPolynomial ι K)) : Prop :=
  (answer = none ∧ ¬ φ G ∣ φ F) ∨ ∃ H, answer = some H ∧ φ F = φ G * φ H

theorem effective_division :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [Fintype ι] [ERep ι] [ERep K]
      (Γ : Type*) [CommGroup Γ] (B : Module.Basis ι ℤ (Additive Γ)),
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate ι ⟶ₑ enumerate K ⟶ₑ
      INPUT (s : List ι) (G F : MvPolynomial (Option (Bool × ι)) K),
      ALL (_ : ∀ i, i ∈ s),
      FIND a : Option (MvPolynomial (Option (Bool × ι)) K),
        divisionAnswer (laurentEval (fun i => (B i).toMul)) G F a) := by
  eff_intro' ι K Γ B s G F hs
  eff_cases h : laurentEval (fun i => (B i).toMul) G ∣ laurentEval (fun i => (B i).toMul) F
  · eff_apply effective_laurent_dvd ι K Γ B s G F hs <;> eff
  · eff_obtain H he := effective_laurent_quotient ι K Γ B s G F hs h
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_use some H
    · eff
    · exact Or.inr ⟨H, rfl, he⟩
  · eff_use none
    · eff
    · exact Or.inl ⟨rfl, h⟩

theorem effective_division_nf [EnumQbar] :
    Can (ALL (ι : Type*) [Fintype ι] [ERep ι] (K : IntermediateField ℚ ℂ)
      (Γ : Type*) [CommGroup Γ] (B : Module.Basis ι ℤ (Additive Γ)),
      decEqE ι ⟶ₑ enumerate ι ⟶ₑ nfData K ⟶ₑ
      INPUT (s : List ι) (G F : MvPolynomial (Option (Bool × ι)) K),
      ALL (_ : ∀ i, i ∈ s),
      FIND a : Option (MvPolynomial (Option (Bool × ι)) K),
        divisionAnswer (laurentEval (fun i => (B i).toMul)) G F a) := by
  let : GQOrbit := GQOrbit.assemblyStep
  eff_intro' ι K Γ B s G F hs
  eff_apply effective_division ι K Γ B s G F hs <;> eff

end
end Q474.Arithmetic
