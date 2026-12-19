import WholeSpreadAction
import PositiveSpreadObjects

/-! # Naturality of a fixed action on a tower of chosen pullbacks

The old coordinate transports by the fixed action, and the new base coordinate
is unchanged. Both descriptions commute with the transition maps, so the
operator is natural on the entire tower, not just on a tail.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spread

namespace Positive.Whole.ActionSpread

variable {S : Scheme.{0}} {D : Atlas S}

section Fixed
variable {R N₀ : Scheme.{0}} {a₀ : N₀ ⟶ D.U} {π₀ : N₀ ⟶ R}
  (C₀ : AtlasAction D a₀ π₀) {I : Type} [Preorder I] {B : Tower I}
  {b : ∀ i, B.obj i ⟶ R}

section Model
variable {N : Tower I} {t : ∀ i, N.obj i ⟶ N₀} {ρ : ∀ i, N.obj i ⟶ B.obj i}
  (ht : N.Natural (Tower.const I N₀) t) (hρ : N.Natural B ρ)
  (sq : ∀ i, IsPullback (t i) (ρ i) π₀ (b i))

include ht hρ in
/-- Every transition between the specified models respects transport. -/
theorem fixed_equivariant {i j : I} (h : i ≤ j) :
    ((C₀.baseChange (sq j)).compBase (B.map h)).Equivariant (C₀.baseChange (sq i)) (N.map h) := by
  intro P r x y hxy
  obtain ⟨hc, he⟩ := (C₀.carries_baseChange_iff (sq j)).mp hxy
  apply (C₀.carries_baseChange_iff (sq i)).mpr
  constructor
  · have et : N.map h ≫ t i = t j := (ht h).trans (Category.comp_id (t j))
    simpa only [Category.assoc, et] using hc
  · simpa only [Category.assoc, hρ.w h] using congrArg (· ≫ B.map h) he

include hρ in
/-- For a given tower only naturality of the two projections is needed.
The anchor at stage `i` is `t i ≫ a₀`. -/
theorem fixed_natural :
    (arrows D (ht.comp (Tower.cartesian_const a₀).natural)).Natural N
      (fun i ↦ (C₀.baseChange (sq i)).act) := by
  intro i j h
  rw [arrows_map]
  exact AtlasAction.Equivariant.operator (fixed_equivariant C₀ ht hρ sq h)
    (anchor_map (ht.comp (Tower.cartesian_const a₀).natural) h)

end Model

/-- If only the stage squares are given, use the induced transition maps.
Neither goodness nor a top element is required. -/
theorem fixed_ofPullback_natural {W : I → Scheme.{0}}
    {t : ∀ i, W i ⟶ N₀} {ρ : ∀ i, W i ⟶ B.obj i}
    (hb : B.Natural (Tower.const I R) b)
    (sq : ∀ i, IsPullback (t i) (ρ i) π₀ (b i)) :
    (arrows D ((Tower.ofPullback_fst (Tower.cartesian_const π₀).natural hb sq).comp
      (Tower.cartesian_const a₀).natural)).Natural
      (Tower.ofPullback (Tower.cartesian_const π₀).natural hb sq)
      (fun i ↦ (C₀.baseChange (sq i)).act) :=
  fixed_natural C₀ (Tower.ofPullback_fst ..) (Tower.ofPullback_snd ..) sq

end Fixed

/-- The fixed node of the parameter diagram, with exactly the anchor family
of `Positive.node_natural` and the models of `Positive.parameterNode`. -/
theorem fixed_parameter_natural (Z : SchFT qbar) (c : Finset ℂ)
    {a₀ : Z.X ⟶ D.U} (C₀ : AtlasAction D a₀ Z.π) :
    (arrows D (node_natural (c := c) Z a₀)).Natural (parameterNode Z c).tower
      (fun i ↦ (C₀.baseChange (Z.cart (parameterMap i.idx)).pb).act) :=
  fixed_ofPullback_natural C₀ (fixed_parameter c).natural
    (fun i ↦ (Z.cart (parameterMap i.idx)).pb)

#print axioms fixed_equivariant
#print axioms fixed_natural
#print axioms fixed_ofPullback_natural
#print axioms fixed_parameter_natural

end Positive.Whole.ActionSpread
