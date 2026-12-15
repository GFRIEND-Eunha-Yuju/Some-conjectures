import PositiveSpecialDiagram
import PositiveModelRange
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S}
def ComplexNode (Z : SchFT qbar) (a : Z.X ⟶ D.U) : Prop :=
  ∃ (X V N Y : SchFT ℂ) (j : X ⟶ V) (q : V ⟶ N)
    (p : N ⟶ Z.baseChange (Sp.map (algebraMap qbar ℂ))) (g : X ⟶ Y)
    (_ : Smooth Y.π) (_ : IsIntegral Y.X) (_ : IsDominant g.hom),
    CoverProperties j q p g ∧ 0 < topologicalKrullDim Y.X ∧ Big (canonical Y.π) ∧
      HasAction D ((j ≫ q ≫ p).hom ≫ (Z.cart (Sp.map (algebraMap qbar ℂ))).hom ≫ a) g.hom

theorem specialize_complex [QuasiCompact D.t] [QuasiSeparated D.t]
    [LocallyOfFiniteType (terminal.from D.U)]
    (Z : SchFT qbar) (a : Z.X ⟶ D.U) (h : ComplexNode (D := D) Z a) :
    NodeCover (D := D) Z a := by
  obtain ⟨X,V,N,Y,j,q,p,g,hs,hi,hg,hc,hd,hb,ha⟩ := h
  obtain ⟨A,hA,X',V',N',Y',j',q',p',g',x,y,comm,hc',ha'⟩ :=
    common_model (D := D) Z a X V N Y j q p g hc ha
  have := hc'.2.2.2.2.2.2.1
  obtain ⟨U,hu,hr⟩ := model_range comm
  exact special_diagram (D := D) Z a hc' ha' y hd hb U hu hr

#print axioms specialize_complex
end
end Positive
