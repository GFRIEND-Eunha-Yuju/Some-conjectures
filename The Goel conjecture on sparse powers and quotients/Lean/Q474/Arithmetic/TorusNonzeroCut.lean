import Q474.Arithmetic.TorusPrimeCut
import Q474.Geometry.TorusWordCode
import Q474.Geometry.UniformTorus

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

def EffectiveTorusNonzero : Prop :=
  Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
    finData ι ⟶ₑ enumField K ⟶ₑ
    INPUT (a : K) (rel : List Rational.Code) (g : ι → K)
      (p : AddMonoidAlgebra K (Option ι → ℤ)),
    ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
      (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
      (hg : ∀ i, g i ≠ 0)
      (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m))
      (_ : p ≠ 0), FIND B : ℕ, ∀ m : ℕ, B < m →
        torusEvaluation (orbitTuple g hg m) p ≠ 0)

theorem effective_torusPolynomial :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ INPUT p : AddMonoidAlgebra K (ι → ℤ),
      getE (torusPolynomial p)) := by
  eff_intro' ι K p
  unfold torusPolynomial
  eff [effective_torusWord]

theorem torus_singleton_proper {ι K : Type} [Fintype ι] [Field K]
    {p : AddMonoidAlgebra K (ι → ℤ)} (hp : p ≠ 0) :
    nodeRadical (torusPresentation K ι) [torusPolynomial p] ≠ ⊥ := by
  have h : p ∈ nodeRadical (torusPresentation K ι) [torusPolynomial p] :=
    Ideal.le_radical (Ideal.subset_span ⟨_,List.mem_cons_self,torusPresentation_polynomial p⟩)
  exact fun he => hp (Ideal.mem_bot.mp (he ▸ h))

theorem torus_singleton_hit {ι K : Type} [Fintype ι] [Field K]
    (z : ℕ → AddMonoidAlgebra K (ι → ℤ) →+* K)
    (p : AddMonoidAlgebra K (ι → ℤ)) (m : ℕ) :
    nodeHit (torusPresentation K ι) z [torusPolynomial p] m ↔ z m p = 0 := by
  simp [nodeHit,torusPresentation_polynomial]

end
end Q474.Arithmetic
