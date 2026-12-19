import IntRep
import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial

namespace ZeroJoin

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 400000

theorem can_source_values :
    Can (ALL (U : Type) [CommRing U] [ERep U] (M : IntermediateField ℚ ℂ) [NumberField M],
      INPUT x : U →+* M, INPUT m d k : ℕ, INPUT y : Fin m → Fin d → M,
      INPUT q : Fin k → MvPolynomial (Fin d) U,
      getE (fun a j => eval₂ x (y a) (q j))) := by
  eff_intro U _ _ M _ x m d k y q
  eff

theorem can_source_eq :
    Can (ALL (U : Type) [CommRing U] [ERep U] (M : IntermediateField ℚ ℂ) [NumberField M],
      INPUT x : U →+* M, INPUT n m d k : ℕ, INPUT σ : Fin n → M → M,
      INPUT y : Fin m → Fin d → M, INPUT q : Fin k → MvPolynomial (Fin d) U,
      INPUT l : Fin k → U,
      getE (fun i a => ∀ j, eval₂ x (y a) (q j) = σ i (x (l j)))) := by
  eff_intro U _ _ M _ x n m d k σ y q l
  eff

theorem can_join :
    Can (ALL (U : Type) [CommRing U] [ERep U] (M : IntermediateField ℚ ℂ) [NumberField M],
      INPUT x : U →+* M, INPUT n m d k : ℕ, INPUT σ : Fin n → M → M,
      INPUT y : Fin m → Fin d → M, INPUT p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U,
      INPUT q : Fin k → MvPolynomial (Fin d) U, INPUT l : Fin k → U,
      getE (fun i a b c => (∀ j, eval₂ x (y a) (q j) = σ i (x (l j))) ∧
        ∀ j, y c j = eval₂ x (Sum.elim (σ i ∘ y b) (y a)) (p j))) := by
  eff_intro U _ _ M _ x n m d k σ y p q l
  eff

#print axioms can_source_values
#print axioms can_source_eq
#print axioms can_join

end ZeroJoin
