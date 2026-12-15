import OAI.NumberTheory.EffectiveVojta.SolverTheorems
import Mathlib

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith

namespace Q478.External
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}
variable {F : Type} [Field F] [NumberField F]

theorem empty_contact (c : Solvers.Homogeneous π D) (h1 : 1 ∈ c.equations)
    (x : X.pt F) :
    Solvers.Contact.count (Sum.inr c : Solvers.Contact π D) x = 0 := by
  classical
  have nohit (w : FinPlace F) :
      ¬ Solvers.Contact.hit (Sum.inr c : Solvers.Contact π D) x w := by
    change ¬ c.hit x w
    rintro ⟨_, u, _, _, hh⟩
    obtain ⟨a, ha, hl⟩ := hh 1 h1 one_ne_zero
    obtain ⟨m, hm⟩ := ha.2
    by_cases hz : 0 = m
    · subst m
      simp at hm
      simpa [hm] using hl
    · simp [MvPolynomial.coeff_one, hz] at hm
  simp [Solvers.Contact.count, nohit]

#print axioms empty_contact
end Q478.External

