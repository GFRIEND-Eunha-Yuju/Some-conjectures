import OAI.NumberTheory.EffectiveVojta.SolverTheorems
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith

namespace Q478.External

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

noncomputable def unitContact (empty : D = ⊥) (embedding : ProjectiveEmbedding π) :
    Solvers.Homogeneous π D where
  S := ∅
  embedding := embedding
  equations := [1]
  cuts := by
    constructor
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      refine ⟨0, ?_⟩
      apply MvPolynomial.isHomogeneous_one
    · intro F inst x u _
      rw [empty]
      change x.support ∈ (∅ : Set X) ↔ _
      simp

theorem one_mem_unitContact (empty : D = ⊥) (embedding : ProjectiveEmbedding π) :
    1 ∈ (unitContact empty embedding).equations :=
  List.mem_singleton.mpr rfl

#print axioms unitContact
#print axioms one_mem_unitContact

end Q478.External
