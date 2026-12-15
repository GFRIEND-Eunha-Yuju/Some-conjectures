import ZeroTableEquiv
import Mathlib.RingTheory.TensorProduct.Maps

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped TensorProduct
namespace ZeroTable

set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000

/-- The algebra structure on qbar is the specified point of the base. -/
theorem can_fiber_equiv :
    Can (INPUT n : ℕ, INPUT m : ℕ,
      ALL (U A : Type) [CommRing U] [CommRing A] [Algebra U A] [Algebra U qbar]
        (P : Algebra.Presentation U A (Fin n) (Fin m)) [Finite (A →ₐ[U] qbar)],
      getE (List.ofFn (fun j => MvPolynomial.map (algebraMap U qbar) (P.relation j))) ⟶ₑ
      SOME (d : ℕ) (e : Fin d ≃ (A →ₐ[U] qbar)),
        getE d ∧ₑ getE (fun j i => e j (P.val i))) := by
  eff_intro n m U A _ _ _ _ P _ h
  let e := Algebra.TensorProduct.liftEquivRight U qbar A qbar
  letI : Finite ((qbar ⊗[U] A) →ₐ[qbar] qbar) := Finite.of_equiv _ e
  eff_obtain d g := can_affine_equiv n m (qbar ⊗[U] A) (P.baseChange qbar)
  · eff
  · eff
  · eff_change getE (List.ofFn (fun j => MvPolynomial.map (algebraMap U qbar) (P.relation j)))
    eff
  eff_use d
  eff_use g.trans e.symm
  eff_split
  · eff
  · eff_change getE (fun j i => g j ((P.baseChange qbar).val i))
    eff

#print axioms can_fiber_equiv
end ZeroTable

