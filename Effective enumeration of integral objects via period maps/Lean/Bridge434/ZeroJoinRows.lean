import ZeroJoinFiber
import ZeroJoinFinite
import ZeroTableAt

open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace ZeroJoin
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_arrow_rows :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [QuasiCompact D.t]
      (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [ERep U]
      (x : Spec (CommRingCat.of qbar) ⟶ D.U),
      INPUT d w : ℕ, ALL (k : ℕ) (T : Chart D U A B d w k),
      getE T.P.relation ⟶ₑ getE (coord T.u x) ⟶ₑ
      SOME (m : ℕ) (r : Fin m ≃ {a : Spec (CommRingCat.of qbar) ⟶ D.R // a ≫ D.t = x}),
        getE m ∧ₑ getE (T.rows r)) := by
  eff_intro S D _ U A B _ _ _ _ _ x d w k T hp hx
  letI := (coord T.u x).toAlgebra
  letI := finite_arrows D x
  have hf : Finite (A →ₐ[U] qbar) := Finite.of_equiv _ (T.fiberEquiv x)
  eff_obtain m e := ZeroTable.can_fiber_at d w U A T.P (coord T.u x) hf
  · eff
  · eff
  · eff
  · eff
  eff_use m
  eff_use e.trans (T.fiberEquiv x).symm
  eff_split
  · eff
  · rw [T.rows_equiv x]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    eff

#print axioms can_arrow_rows
end ZeroJoin
