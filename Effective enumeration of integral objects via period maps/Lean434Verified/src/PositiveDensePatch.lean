import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
namespace Positive
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {X Y : Scheme.{0}} {ρ : Y ⟶ Sp K}
  (g : X ⟶ Y) (e : ProjectiveEmbedding ρ)

theorem dense_patch [IrreducibleSpace Y] [IsDominant g] :
    ∃ i : Fin e.n, Dense (g '' ((g ⁻¹ᵁ (e.patch i).U : X.Opens) : Set X)) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨P,hP,hy⟩ := e.patches_cover y
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
  refine ⟨i,dense_iff_inter_open.mpr ?_⟩
  intro U hU hn
  have hi := nonempty_preirreducible_inter hU (e.patch i).U.isOpen hn ⟨y,hy⟩
  obtain ⟨_,⟨hx,hp⟩,x,rfl⟩ := dense_iff_inter_open.mp g.denseRange _
    (hU.inter (e.patch i).U.isOpen) hi
  exact ⟨_,hx,x,hp,rfl⟩

def densePatchCoords (i : Fin e.n) (j : Fin e.n) : X.Raw :=
  g.rawMap ((e.patch i).z j)

theorem densePatchCoords_reg (i j : Fin e.n) :
    X.RegOn (g ⁻¹ᵁ (e.patch i).U) (densePatchCoords g e i j) :=
  ((e.patch i).reg j).map g

theorem densePatchCoords_eval (i : Fin e.n) {F : Type} [Field F]
    (z : X.pt F) (j : Fin e.n) :
    z.eval (densePatchCoords g e i j) = (e.patch i).ev (g.pt z) j :=
  (Scheme.pt.eval_pt g z ((e.patch i).z j)).symm

end
end Positive
