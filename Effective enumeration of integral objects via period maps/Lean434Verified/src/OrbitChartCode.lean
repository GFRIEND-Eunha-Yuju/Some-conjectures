import OrbitChartReps
import ZeroInputDecode
import ZeroInputPoint

open AlgebraicGeometry CategoryTheory Bridge434.Cech MvPolynomial ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace OrbitChart
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 2700
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_first_codes :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [QuasiCompact D.t]
      (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A],
      INPUT n d w k : ℕ, ALL (T : Chart D U A B d w k)
        (z : Fin n → (Spec (CommRingCat.of qbar) ⟶ D.U)),
      INPUT f : Fin w → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (f j)) = T.P.relation)
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      getE (fun i j => coord T.u (z i) (T.l j)) ⟶ₑ
      SOME (m : ℕ) (g : Fin m ≃ Subtype (First (D := D) z)),
        getE m ∧ₑ getE (fun i => (g i).val)) := by
  eff_intro S D _ U A B _ _ _ _ n d w k T z f q hf hq hz
  letI := baseRep T.l
  eff_have hl : getE T.l
  · eff_apply can_base_generators U k T.l
  eff_have hp : getE (readPoly T.l d)
  · eff_apply can_read_poly U k d T.l <;> eff
  eff_have hr : getE T.P.relation
  · rw [← hf]
    eff
  eff_have hx : getE (fun i => coord T.u (z i))
  · eff_intro i
    eff_apply can_base_point_qbar U k T.l (coord T.u (z i))
    eff_change getE ((fun t j => coord T.u (z t) (T.l j)) i)
    eff
  eff_apply can_first S D U A B n d w k T z (fun j => readPoly T.l d (q j)) hq <;> eff

#print axioms can_first_codes
end OrbitChart
