import PositiveSpreadArrow
import PositiveSpreadProperties
import PositiveSpreadObjects

open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spread
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false

def HasAction {S : Scheme.{0}} (D : Atlas S) {X Y : Scheme.{0}}
    (a : X ⟶ D.U) (g : X ⟶ Y) : Prop :=
  ∃ h : pullback D.t a ⟶ X, h ≫ g = pullback.snd D.t a ≫ g ∧
    h ≫ a = pullback.fst D.t a ≫ D.s

variable {S : Scheme.{0}} {D : Atlas S} [QuasiCompact D.t] [QuasiSeparated D.t]
    [LocallyOfFiniteType (terminal.from D.U)]

theorem spread_diagram {c : Finset ℂ} (Z : SchFT qbar) (a : Z.X ⟶ D.U)
    {X V N Y : ∀ i : Scope c, SFT (parameterTower.obj i.idx)}
    {UX : Unif parameterTower X} {UV : Unif parameterTower V}
    {UN : Unif parameterTower N} {UY : Unif parameterTower Y}
    {j : ∀ i, X i ⟶ V i} {q : ∀ i, V i ⟶ N i}
    {p : ∀ i, N i ⟶ Z.baseChange (parameterMap i.idx)} {g : ∀ i, X i ⟶ Y i}
    (hj : UX.Hom UV j) (hq : UV.Hom UN q) (hp : UN.Hom (parameterNode Z c) p)
    (hg : UX.Hom UY g)
    (h : CoverProperties (j ⊤) (q ⊤) (p ⊤) (g ⊤))
    (ha : HasAction D ((j ⊤ ≫ q ⊤ ≫ p ⊤).hom ≫ (Z.cart (parameterMap ⊤)).hom ≫ a)
      (g ⊤).hom) :
    ∀ᶠ i in stages (Scope c), CoverProperties (j i) (q i) (p i) (g i) ∧
      HasAction D ((j i ≫ q i ≫ p i).hom ≫ (Z.cart (parameterMap i.idx)).hom ≫ a)
        (g i).hom := by
  obtain ⟨l,h₁,h₂⟩ := ha
  have hn := (hj.comp (hq.comp hp)).cartesian.natural.comp (node_natural Z a)
  exact (spread_properties hj hq hp hg h).and (spread_arrow (D := D) hg hn l h₁ h₂)

#print axioms spread_diagram
end
end Positive
