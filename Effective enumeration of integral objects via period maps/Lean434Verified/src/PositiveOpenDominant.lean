import Mathlib

open AlgebraicGeometry CategoryTheory
namespace Positive

universe u

theorem open_dominant {X Y X' Y' : Scheme.{u}} [IrreducibleSpace Y']
    {a : X' ⟶ X} {g' : X' ⟶ Y'} {g : X ⟶ Y} {b : Y' ⟶ Y}
    (sq : IsPullback a g' g b) (U : Y.Opens) (hu : (U : Set Y) ⊆ Set.range g)
    (hn : ((b ⁻¹ᵁ U : Y'.Opens) : Set Y').Nonempty) : IsDominant g' := by
  have hr : Set.range g' = b ⁻¹' Set.range g := by
    rw [← Scheme.Pullback.range_snd, ← sq.isoPullback_inv_snd]
    change Set.range g' = Set.range (g' ∘ sq.isoPullback.inv)
    exact (sq.isoPullback.inv.surjective.range_comp g').symm
  constructor
  change Dense (Set.range g')
  rw [hr]
  exact ((b ⁻¹ᵁ U).isOpen.dense hn).mono (fun _ h => hu h)

end Positive
