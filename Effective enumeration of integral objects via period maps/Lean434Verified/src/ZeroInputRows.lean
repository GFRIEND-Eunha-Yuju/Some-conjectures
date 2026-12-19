import ZeroInputDecode
import ZeroInputPoint
import ZeroJoinRows
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace ZeroJoin
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_input_rows :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [QuasiCompact D.t]
      (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (x : Spec (CommRingCat.of qbar) ⟶ D.U),
      INPUT d w k : ℕ, ALL T : Chart D U A B d w k,
      INPUT f : Fin w → Code, ALL (_ : (fun j => readPoly T.l d (f j)) = T.P.relation),
      getE (fun j => coord T.u x (T.l j)) ⟶ₑ
      SOME (m : ℕ) (r : Fin m ≃ {a : Spec (CommRingCat.of qbar) ⟶ D.R // a ≫ D.t = x}),
        getE m ∧ₑ getE (T.rows r)) := by
  eff_intro S D _ U A B _ _ _ _ x d w k T f hf hx
  letI := baseRep T.l
  eff_have hp : getE (readPoly T.l d)
  · eff_apply can_read_poly U k d T.l <;> eff
  eff_have hr : getE T.P.relation
  · rw [← hf]
    eff
  eff_have hu : getE (coord T.u x)
  · eff_apply can_base_point_qbar U k T.l (coord T.u x) <;> eff
  eff_apply can_arrow_rows S D U A B x d w k T <;> eff

#print axioms can_input_rows
end ZeroJoin
