import ZeroTableFiber

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace ZeroTable

set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3000000

theorem can_fiber_at :
    Can (INPUT n : ℕ, INPUT m : ℕ,
      ALL (U A : Type) [CommRing U] [CommRing A] [Algebra U A] [ERep U]
        (P : Algebra.Presentation U A (Fin n) (Fin m)),
      getE P.relation ⟶ₑ
      INPUT x : U →+* qbar,
      letI := x.toAlgebra
      ALL (_ : Finite (A →ₐ[U] qbar)),
      SOME (d : ℕ) (e : Fin d ≃ (A →ₐ[U] qbar)),
        getE d ∧ₑ getE (fun j i => e j (P.val i))) := by
  eff_intro n m U A _ _ _ _ P h x hf
  letI := x.toAlgebra
  letI : Finite (A →ₐ[U] qbar) := hf
  eff_apply can_fiber_equiv n m U A P
  · eff
  · eff
  · eff_change getE (List.ofFn (fun j => MvPolynomial.map x (P.relation j)))
    eff

#print axioms can_fiber_at
end ZeroTable
