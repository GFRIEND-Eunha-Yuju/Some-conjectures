import Q474.Counter.PatchCut

namespace Q474.Arithmetic
open Q474.Geometry Q474.Counter Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

inductive PatchTailExists {ι K : Type} [Fintype ι] [Field K] [NumberField K] {n : ℕ}
    (g : ι → K) (hg : ∀ i, g i ≠ 0)
    (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (l d P C B : ℕ) : Prop
  | intro (L : Type) [Field L] [NumberField L] (e : K ≃+* L)
      (tail : PatchGraphTail e g hg p l d P C B)

def EffectivePatchGraph : Prop :=
  Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
    finData ι ⟶ₑ enumField K ⟶ₑ
    INPUT (a : K) (rel : List Rational.Code) (g : ι → K)
      (n : ℕ) (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (d : ℕ → ℕ),
    ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
      (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
      (hg : ∀ i, g i ≠ 0)
      (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m))
      (_ : ∀ i, Prime (p i)) (_ : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
      (_ : ∀ l, 0 < d l),
    FIND t : ℕ × ℕ × ℕ × ℕ,
      0 < t.2.1 ∧ PatchTailExists g hg p t.1 (d t.1) t.2.1 t.2.2.1 t.2.2.2)

end
end Q474.Arithmetic
