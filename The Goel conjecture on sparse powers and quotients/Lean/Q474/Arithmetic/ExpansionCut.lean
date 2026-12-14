import Q474.Arithmetic.TorusNonzeroCut

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped NumberField Classical
noncomputable section

def TorusExpansionCut {ι K : Type} [Field K] [NumberField K] [Fintype ι]
    (g : ι → K) (hg : ∀ i, g i ≠ 0)
    (x : AddMonoidAlgebra K (Option ι → ℤ)) (B : ℕ) : Prop :=
  ∀ m : ℕ, B < m → ∀ v : FinPlace K,
    v.valuation K (torusEvaluation (orbitTuple g hg m) x) ≤ 1 →
      ∀ u ∈ x.coeff.support, v.valuation K (∏ i, g i ^ u (some i)) ≤ 1

def EffectiveTorusExpansion : Prop :=
  Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
    finData ι ⟶ₑ enumField K ⟶ₑ
    INPUT (a : K) (rel : List Rational.Code) (g : ι → K)
      (x : AddMonoidAlgebra K (Option ι → ℤ)),
    ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
      (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
      (hg : ∀ i, g i ≠ 0)
      (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m))
      (_ : x ≠ 0), FIND B : ℕ, TorusExpansionCut g hg x B)

end
end Q474.Arithmetic
