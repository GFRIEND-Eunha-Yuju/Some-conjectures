import OrbitChartReflect
import ZeroJoinRows
import ZeroJoinEff

open AlgebraicGeometry CategoryTheory Bridge434.Cech MvPolynomial ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace OrbitChart
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 2700
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_test :
    Can (ALL (U : Type) [CommRing U] [ERep U],
      INPUT x y : U →+* qbar, INPUT m d k : ℕ,
      INPUT rows : Fin m → Fin d → qbar, INPUT q : Fin k → MvPolynomial (Fin d) U,
      INPUT l : Fin k → U,
      getE (∃ a, ∀ j, eval₂ y (rows a) (q j) = x (l j))) := by
  eff_intro U _ _ x y m d k rows q l
  eff

theorem can_rel :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [QuasiCompact D.t]
      (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [ERep U],
      INPUT n d w k : ℕ, ALL (T : Chart D U A B d w k)
        (z : Fin n → (Spec (CommRingCat.of qbar) ⟶ D.U)),
      INPUT q : Fin k → MvPolynomial (Fin d) U, ALL (_ : T.SourceRep q),
      getE T.P.relation ⟶ₑ getE T.l ⟶ₑ getE (fun i => coord T.u (z i)) ⟶ₑ
      getE (fun i j => Rel (D := D) (z j) (z i))) := by
  eff_intro S D _ U A B _ _ _ _ _ n d w k T z q hq hp hl hz
  eff_intro i j
  eff_obtain m r (hr) := can_arrow_rows S D U A B (z i) d w k T
  · eff
  · eff
  · eff
  · eff_change getE ((fun t => coord T.u (z t)) i)
    eff
  rw [rel_iff T (z j) (z i) r hq]
  eff_apply can_test U ((fun t => coord T.u (z t)) j) ((fun t => coord T.u (z t)) i)
    m d k (T.rows r) q T.l <;> eff

#print axioms can_test
#print axioms can_rel
end OrbitChart
