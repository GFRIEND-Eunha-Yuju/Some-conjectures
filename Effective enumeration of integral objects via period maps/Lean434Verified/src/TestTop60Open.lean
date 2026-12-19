import TestTop60Cut
import OAI.NumberTheory.Transcendence.Geo.Log.FormDegree
import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-! Natural comparison for the top degree on a space equipped with a
 differential theory, before choosing the logarithmic pair. -/
noncomputable section
namespace Q478.Top60
open Function OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.DiffSpace
set_option autoImplicit false
set_option maxHeartbeats 85000
open CategoryTheory
attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god CxSh.Arrow.rg AbSh.single
variable {A D : DiffSpace} {d : ℤ}

def pieceEquiv (h : A.diff.cdga.cx.IsLE d) (q : ℤ) :
    ((derivedF d).obj A).H (q+d) ≃+ (A.diff.piece d).H q :=
  topEquiv h q

lemma pieceEquiv_natural (f : A ⟶ D) (h : D.diff.cdga.cx.IsLE d)
    (k : A.diff.cdga.cx.IsLE d) (q : ℤ) (x) :
    (f.allows.pieceMap d).H q (pieceEquiv h q x) =
      pieceEquiv k q (((derivedF d).map f).H (q+d) x) :=
  topEquiv_natural f.allows.map.cx h k q x

lemma piece_injective (f : A ⟶ D) (h : D.diff.cdga.cx.IsLE d)
    (k : A.diff.cdga.cx.IsLE d) (q : ℤ)
    (hi : Injective (((derivedF d).map f).H (q+d))) :
    Injective ((f.allows.pieceMap d).H q) := by
  intro a b e
  obtain ⟨x,rfl⟩ := (pieceEquiv h q).surjective a
  obtain ⟨y,rfl⟩ := (pieceEquiv h q).surjective b
  rw [pieceEquiv_natural f h k, pieceEquiv_natural f h k] at e
  exact congrArg (pieceEquiv h q) (hi ((pieceEquiv k q).injective e))

end Q478.Top60
