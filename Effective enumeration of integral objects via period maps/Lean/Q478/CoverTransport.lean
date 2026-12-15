import Q478.CoverLinear
import Q478.CoverGenerators

namespace Q478.Cover

universe u

/-- The local generators and arrow representatives suffice. The restricted
monodromy need only factor through their transport subgroup. -/
theorem transport_boundary_cover {C P I A : Type*} {J : I → Type*} {K n : Type u}
    [Field K] [Group P] [Fintype n] [DecidableEq n] [Fintype C]
    [Finite I] [∀ i, Finite (J i)] [Finite A]
    (localGen : ∀ i : I, J i → (Matrix n n K)ˣ) (arrow : A → (Matrix n n K)ˣ)
    (k : C → ℕ) (m : ℕ)
    (T : (c : C) → Fin (k c) → transportSubgroup localGen arrow)
    (ρ : P →* transportSubgroup localGen arrow) :
    ∃ q : FiniteImage (transportSubgroup localGen arrow),
      (∀ c (a : Fin (k c) → Fin m), boundaryWord (T c) a ≠ 1 →
        ∀ g : transportSubgroup localGen arrow, ∀ x : q.carrier,
          q.map (g * boundaryWord (T c) a * g⁻¹) * x ≠ x) ∧
      (∀ x : q.carrier, {p : P | q.map (ρ p) * x = x} = ↑(q.map.comp ρ).ker) := by
  obtain ⟨S, hS, words⟩ := transportWord_finite_generators localGen arrow
  exact linear_boundary_cover (transportSubgroup localGen arrow).subtype
    (fun _ _ h => Subtype.ext h) S hS (fun g => (words g.val).mp g.property) k m T ρ

end Q478.Cover
