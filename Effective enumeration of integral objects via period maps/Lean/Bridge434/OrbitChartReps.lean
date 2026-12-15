import OrbitChartEff
import OrbitChartFirst

open AlgebraicGeometry CategoryTheory Bridge434.Cech MvPolynomial ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace OrbitChart
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 2700
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_first :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [QuasiCompact D.t]
      (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [ERep U],
      INPUT n d w k : ℕ, ALL (T : Chart D U A B d w k)
        (z : Fin n → (Spec (CommRingCat.of qbar) ⟶ D.U)),
      INPUT q : Fin k → MvPolynomial (Fin d) U, ALL (_ : T.SourceRep q),
      getE T.P.relation ⟶ₑ getE T.l ⟶ₑ getE (fun i => coord T.u (z i)) ⟶ₑ
      SOME (m : ℕ) (g : Fin m ≃ Subtype (First (D := D) z)),
        getE m ∧ₑ getE (fun i => (g i).val)) := by
  eff_intro S D _ U A B _ _ _ _ _ n d w k T z q hq hp hl hz
  let R := fun i j => Rel (D := D) (z j) (z i)
  eff_have hR : getE R
  · eff_apply can_rel S D U A B n d w k T z q hq <;> eff
  eff_obtain m g (hg) := can_minimal_rows n R
  · eff
  · eff
  eff_use m
  eff_use g
  eff_split <;> eff

#print axioms can_first
end OrbitChart
