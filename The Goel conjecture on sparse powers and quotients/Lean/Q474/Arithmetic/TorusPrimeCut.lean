import Q474.TorusPrime
import Q474.Counter.BoundaryPrimes
import Q474.Arithmetic.LaurentFactors

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped NumberField Classical
noncomputable section

def TorusPrimeCut {ι K : Type} [Field K] [NumberField K] [Fintype ι] {n : ℕ}
    (g : ι → K) (hg : ∀ i, g i ≠ 0)
    (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (H B : ℕ) : Prop :=
  ∀ m : ℕ, B < m → ∀ i : Fin n, 1 < ((p i).coeff.support.image (fun w => w ∘ some)).card →
    let z := fun j => torusEvaluation (orbitTuple g hg m) (p j)
    ∃ v : FinPlace K, ¬ v.resPrime.val ∣ H ∧ v.valuation K (m : K) = 1 ∧
      (Counter.placeOrder v K).ord (z i) = 1 ∧
      ∀ j, j ≠ i → (Counter.placeOrder v K).ord (z j) = 0

def EffectiveTorusPrime : Prop :=
  Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
    finData ι ⟶ₑ enumField K ⟶ₑ
    INPUT (a : K) (rel : List Rational.Code) (g : ι → K) (n : ℕ)
      (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (H : ℕ),
    ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
      (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
      (hg : ∀ i, g i ≠ 0)
      (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m))
      (_ : ∀ i, Prime (p i)) (_ : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
      (_ : 0 < H), FIND B : ℕ, TorusPrimeCut g hg p H B)

theorem torusPrimeCut_exists {ι K : Type} [Field K] [NumberField K] [Fintype ι] {n : ℕ}
    (g : ι → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m))
    (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ))
    (hp : ∀ i, Prime (p i)) (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (H : ℕ) (hH : 0 < H) : ∃ B, TorusPrimeCut g hg p H B := by
  let S : Finset (FinPlace K) := Counter.indexPlaces ∅ H hH
  have h (i : Fin n) : ∃ B : ℕ, ∀ m : ℕ, B < m →
      1 < ((p i).coeff.support.image (fun w => w ∘ some)).card →
      let z := fun j => torusEvaluation (orbitTuple g hg m) (p j)
      ∃ v : FinPlace K, ¬ v.resPrime.val ∣ H ∧ v.valuation K (m : K) = 1 ∧
        (Counter.placeOrder v K).ord (z i) = 1 ∧
        ∀ j, j ≠ i → (Counter.placeOrder v K).ord (z j) = 0 := by
    by_cases hi : 1 < ((p i).coeff.support.image (fun w => w ∘ some)).card
    · obtain ⟨B,hB⟩ := torus_prime g hg hind p hp hd i hi S
      refine ⟨B,fun m hm _ => ?_⟩
      obtain ⟨v,hv,hu,h1,h0⟩ := hB m hm
      exact ⟨v,fun hv' => hv ((Counter.mem_indexPlaces_iff_dvd ∅ H hH v).mpr
        ⟨hv',Finset.notMem_empty _⟩),hu,h1,h0⟩
    exact ⟨0,fun _ _ h => (hi h).elim⟩
  choose b hb using h
  exact ⟨Finset.univ.sup b,fun m hm i => hb i m
    (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hm)⟩

end
end Q474.Arithmetic
