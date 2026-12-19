import PositiveRawTargets
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {V X : Scheme.{0}}

theorem dense_avoid (π : V ⟶ Sp qbar) [LocallyOfFiniteType π]
    (g : V ⟶ X) (W : V.Opens) (hd : Dense (g '' (W : Set V)))
    (Z : Set X) (hZ : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∃ z : V.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧ g z.support ∉ Z := by
  have he : (Zᶜ : Set X).Nonempty := Set.nonempty_compl.mpr hn
  obtain ⟨_,hz,v,hv,rfl⟩ := dense_iff_inter_open.mp hd _ hZ.isOpen_compl he
  obtain ⟨z,h⟩ := π.exists_geom_of_locallyClosed (Sp.pt (RingHom.id qbar))
    (show ((W : Set V) ∩ g ⁻¹' Zᶜ).Nonempty from ⟨v,hv,hz⟩)
    (W.isOpen.inter (hZ.isOpen_compl.preimage g.continuous)).isLocallyClosed
  exact ⟨z.val,z.property,h.1,h.2⟩

theorem support_default (z : V.pt qbar) : z.hom default = z.support := by
  exact congrArg (fun t => z.hom t) (Subsingleton.elim _ _)

#print axioms dense_avoid
end Positive
