import CechAtlas
import CechEffective

open AlgebraicGeometry CategoryTheory

namespace Bridge434.Cech

universe u

variable {A S V : Scheme.{u}} {D : Atlas S} {a : A ⟶ S}

theorem Datum.invariant_desc_existsUnique [Etale a] [Surjective a]
    (datum : Datum D a) (u : D.U ⟶ V) (hu : D.s ≫ u = D.t ≫ u) :
    ∃! l : S ⟶ V, a ≫ l = datum.obj ≫ u := by
  apply etale_desc_existsUnique a (datum.obj ≫ u)
  change p1 a ≫ datum.obj ≫ u = p2 a ≫ datum.obj ≫ u
  rw [← Category.assoc, ← Category.assoc, ← datum.source, ← datum.target,
    Category.assoc, Category.assoc, hu]

end Bridge434.Cech
