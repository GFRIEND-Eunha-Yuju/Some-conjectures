import PositiveSpreadDiagram
import PositiveFlatComplex
import PositiveSpecialAction
open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spread
namespace Positive
noncomputable section
set_option maxHeartbeats 11000000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} [QuasiCompact D.t] [QuasiSeparated D.t]
    [LocallyOfFiniteType (terminal.from D.U)]

theorem common_model (Z : SchFT qbar) (a : Z.X ⟶ D.U) (X V N Y : SchFT ℂ)
    (j : X ⟶ V) (q : V ⟶ N) (p : N ⟶ Z.baseChange (parameterMap ⊤)) (g : X ⟶ Y)
    (hc : CoverProperties j q p g)
    (ha : HasAction D ((j ≫ q ≫ p).hom ≫ (Z.cart (parameterMap ⊤)).hom ≫ a) g.hom) :
    ∃ (A : Subalgebra qbar ℂ) (_ : Algebra.FiniteType qbar A)
      (X' V' N' Y' : SFT (Sp A))
      (j' : X' ⟶ V') (q' : V' ⟶ N')
      (p' : N' ⟶ Z.baseChange (Sp.map (algebraMap qbar A))) (g' : X' ⟶ Y')
      (x : SFT.Cart (Sp.map A.val.toRingHom) X X')
      (y : SFT.Cart (Sp.map A.val.toRingHom) Y Y'),
      x.Comm y g g' ∧ CoverProperties j' q' p' g' ∧
      HasAction D ((j' ≫ q' ≫ p').hom ≫ (Z.cart (Sp.map (algebraMap qbar A))).hom ≫ a) g'.hom := by
  obtain ⟨c,_,⟨X₀,⟨ux⟩⟩,⟨V₀,⟨uv⟩⟩,⟨N₀,⟨un⟩⟩,⟨Y₀,⟨uy⟩⟩⟩ :=
    (spread_objects X V N Y).exists
  obtain ⟨d,h,⟨j₀,hj⟩,⟨q₀,hq⟩,⟨p₀,hp⟩,⟨g₀,hg⟩⟩ :=
    (spread_chain ux uv un (parameterNode Z c) uy j q p g).exists
  have hs := spread_diagram (D := D) (c := d) Z a hj hq hp hg hc ha
  obtain ⟨e,he,hh⟩ := hs.from_scope.exists
  let i : Scope d := Scope.of e he
  refine ⟨Algebra.adjoin qbar (e : Set ℂ),RingTower.finiteType_fg qbar ℂ e,
    _,_,_,_,j₀.val i,q₀.val i,p₀.val i,g₀.val i,(ux.res h).cart (le_top : i ≤ _),
    (uy.res h).cart (le_top : i ≤ _),hg.comm (le_top : i ≤ _),?_⟩
  exact hh ⊥

#print axioms common_model
end
end Positive
