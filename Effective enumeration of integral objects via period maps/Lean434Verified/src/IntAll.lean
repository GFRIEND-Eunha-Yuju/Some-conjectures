import IntExtensionAuto

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia

namespace Q478.External

set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 1600

theorem can_int_all_factors :
    Can (ALL (K : Type) [Field K] [NumberField K]
      (E : IntermediateField ℚ ℂ) [NumberField E] [Algebra K E] [IsGalois K E],
      nfData E ⟶ₑ
      ALL (k : List K) (_ : IntermediateField.adjoin ℚ {x | x ∈ k} = ⊤),
      getE (k.map (algebraMap K E)) ⟶ₑ
      INPUT n m : ℕ, ALL (p : Fin n → Ideal (𝓞 K))
        (_ : ∀ i, (p i).IsMaximal) (_ : ∀ i, p i ≠ ⊥)
        (l : Fin n → List (𝓞 K)) (_ : ∀ i, Ideal.span {z | z ∈ l i} = p i),
      getE (fun i => (l i).map (algebraMap (𝓞 K) (𝓞 E))) ⟶ₑ
      ALL (L : Fin m → IntermediateField K E), INPUT b : Fin m → List E,
      ALL (_ : ∀ j, IntermediateField.adjoin K {x | x ∈ b j} = L j)
        (A : Fin m → Type) (R : Type) [∀ j, CommRing (A j)] [CommRing R]
        [∀ j, Algebra R (A j)] [∀ j, Algebra R (L j)]
        (_ : ∀ i j, ∀ q : Ideal (𝓞 (L j)), q.IsPrime → q.LiesOver (p i) →
          ∀ r : R, integralAt q (algebraMap R (L j) r))
        (φ : ∀ j, A j →ₐ[R] (L j)) (S : ∀ j, List (A j))
        (_ : ∀ j, Algebra.adjoin R {z | z ∈ S j} = ⊤),
      getE (fun j => (S j).map (fun z => algebraMap (L j) E (φ j z))) ⟶ₑ
      getE (∀ i : Fin n, ∃ j : Fin m, ∃ (q : Ideal (𝓞 (L j))) (_ : q.IsPrime),
        q.LiesOver (p i) ∧ q.ramificationIdx (𝓞 K) = 1 ∧
        ∃! ψ : A j →+* (localAlgebra (F := L j) ℤ q),
          ∀ z, (ψ z : L j) = φ j z)) := by
  eff_intro K _ _ E _ _ _ he k hk hk' n m p hp hn l hl hm L b hb A R _ _ _ _ base φ S hS hx
  eff_have ht : getE (fun (i : Fin n) (j : Fin m) =>
      ∃ (q : Ideal (𝓞 (L j))) (_ : q.IsPrime),
        q.LiesOver (p i) ∧ q.ramificationIdx (𝓞 K) = 1 ∧
        ∃! ψ : A j →+* (localAlgebra (F := L j) ℤ q),
          ∀ z, (ψ z : L j) = φ j z)
  · eff_intro i j
    haveI := hp i
    eff_apply can_int_extension_auto K E (L j) (p i) (hn i) (l i) (hl i)
      (A j) R (base i j) (φ j) (S j) (hS j) k hk (b j) (hb j)
    all_goals eff
  eff

#print axioms can_int_all_factors

end Q478.External
