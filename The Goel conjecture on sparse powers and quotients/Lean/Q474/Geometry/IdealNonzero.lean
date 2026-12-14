import Q474.Geometry.EffectiveGeometry
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry
noncomputable section
attribute [local instance] effective_geometry

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]

def idealNonzero (I : X.IdealSheafData) : Prop :=
  I.stalk (genericPoint X) = ⊤

theorem idealNonzero_iff_span {I : X.IdealSheafData} {s : X.Raw}
    (hs : ∀ x, I.stalk x = Ideal.span {s x}) :
    idealNonzero I ↔ X.atGen s ≠ 0 := by
  rw [idealNonzero,hs,Ideal.span_singleton_eq_top]
  change IsUnit (X.atGen s) ↔ _
  exact isUnit_iff_ne_zero

theorem idealNonzero_iff {I : X.IdealSheafData} {L : X.Line} {s : X.Raw}
    (hs : Cuts I L s) : idealNonzero I ↔ X.atGen s ≠ 0 :=
  idealNonzero_iff_span hs.stalk

theorem open_nonempty_iff_surjective (Y : SchFT K) (U : Y.X.Opens) :
    (U : Set Y.X).Nonempty ↔ Surjective (Y.openSub U).toBase.hom := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨fun _ => ⟨⟨y,hy⟩,Subsingleton.elim _ _⟩⟩
  · intro h
    obtain ⟨u,_⟩ := (Y.openSub U).toBase.hom.surjective
      (show Sp K from ⟨⊥,Ideal.isPrime_bot⟩)
    exact ⟨u.val,u.property⟩

theorem idealNonzero_open (I : X.IdealSheafData) :
    idealNonzero I ↔ (I.support.compl : Set X).Nonempty := by
  have he : idealNonzero I ↔ genericPoint X ∈ I.support.compl := by
    change I.stalk (genericPoint X) = ⊤ ↔ genericPoint X ∉ I.support
    rw [I.mem_support_iff_stalk_ne_top,not_ne_iff]
  rw [he]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨x,hx⟩ =>
    (genericPoint_specializes x).mem_open I.support.compl.isOpen hx⟩

theorem semi_idealNonzero :
    Can (EFIELD k, ESCH k Y, INPUT I : Y.X.IdealSheafData,
      ALL (_ : IsIntegral Y.X), semi (idealNonzero I)) := by
  eff_intro' k Y I hi
  rw [idealNonzero_open,open_nonempty_iff_surjective Y]
  eff

end
end Q474.Geometry
