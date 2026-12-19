import OAI.NumberTheory.EffectiveVojta.SolverTheorems
import Mathlib

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith

namespace Q478.External

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {D : Set X}

def unitEquationCode : Poly := [([], [(1, 1)])]

@[simp] theorem unitEquationCode_val (α : K) (n : ℕ) :
    unitEquationCode.val α n = 1 := by
  simp [unitEquationCode, Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly,
    Coeff.eval]

def unitContactCode (r : Recipe) : ContactCode := ([], true, [(r, [unitEquationCode])])

theorem unitContact_hasCode (c : Solvers.Homogeneous π D) (α : K)
    (P : Patch π) (r : Recipe) (hS : c.S = ∅) (he : c.equations = [1])
    (hr : c.embedding.HasCode α P r) :
    c.HasCode α P (unitContactCode r) := by
  refine ⟨?_, rfl, r, [unitEquationCode], rfl, hr, ?_⟩
  · simp [ContactCode.Excludes, hS]
  · simp [he]

theorem unitContact_presented (c : Solvers.Homogeneous π D) (α : K)
    (P : Patch π) (r : Recipe) (hS : c.S = ∅) (he : c.equations = [1])
    (hr : c.embedding.HasCode α P r) :
    Solvers.Contact.Presented (Sum.inr c : Solvers.Contact π D) α P (unitContactCode r) :=
  unitContact_hasCode c α P r hS he hr

#print axioms unitContact_hasCode
#print axioms unitContact_presented

end Q478.External
