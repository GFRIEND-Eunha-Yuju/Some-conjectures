import CechIndex
import CechRestriction

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech

universe u

variable {A S : Scheme.{u}} (a : A ⟶ S)

noncomputable abbrev tripleBase : triple a ⟶ S :=
  pullback.fst (base a) a ≫ base a

@[reassoc] theorem diag_base : diag a ≫ base a = a := by
  change diag a ≫ p1 a ≫ a = a
  rw [← Category.assoc, diag_p1, Category.id_comp]

@[reassoc] theorem p12_base : p12 a ≫ base a = tripleBase a := rfl

@[reassoc] theorem p13_base : p13 a ≫ base a = tripleBase a := by
  change p13 a ≫ p1 a ≫ a = p12 a ≫ p1 a ≫ a
  rw [p13_p1_assoc, p12_p1_assoc]

@[reassoc] theorem p23_base : p23 a ≫ base a = tripleBase a := by
  change p23 a ≫ p1 a ≫ a = p12 a ≫ p1 a ≫ a
  rw [p23_p1_assoc, p12_p1_assoc, q2_base, q1_base]

end Bridge434.Cech
