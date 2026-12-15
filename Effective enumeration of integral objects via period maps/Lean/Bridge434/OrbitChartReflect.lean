import OrbitChartBase
import ZeroJoinReflect

open AlgebraicGeometry CategoryTheory Bridge434.Cech MvPolynomial ZeroJoin
namespace OrbitChart
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} {U A B M : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Field M]
  {d w k m : ℕ} (T : Chart D U A B d w k)
  (x y : Spec (CommRingCat.of M) ⟶ D.U)
  (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = y})

theorem rel_iff {q : Fin k → MvPolynomial (Fin d) U} (hq : T.SourceRep q) :
    Rel (D := D) x y ↔
      ∃ a, ∀ j, eval₂ (coord T.u y) (T.rows r a) (q j) = coord T.u x (T.l j) := by
  have hv (a : Fin m) (j : Fin k) :
      coord T.u ((r a).val ≫ D.s) (T.l j) =
        eval₂ (coord T.u y) (T.rows r a) (q j) := by
    have e := T.source_value hq (r a).val j
    rw [(r a).property] at e
    exact e
  constructor
  · rintro ⟨u, hs, ht⟩
    obtain ⟨a, ha⟩ := r.surjective ⟨u, ht⟩
    refine ⟨a, fun j => ?_⟩
    rw [← hv a j, ha]
    exact congrArg (fun z => coord T.u z (T.l j)) hs
  · rintro ⟨a, ha⟩
    exact ⟨(r a).val, coord_inj T.u (T.source_ext fun j => (hv a j).trans (ha j)),
      (r a).property⟩

#print axioms rel_iff
end OrbitChart
