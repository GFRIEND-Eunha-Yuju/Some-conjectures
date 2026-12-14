import OAI.NumberTheory.EffectiveVojta.SolverTheorems

open OAI.NumberTheory.EffectiveVojta (Input Cut)
open OAI.NumberTheory.EffectiveVojta.Solvers
namespace Q474

set_option synthInstance.maxSize 1000

/-- A single partial recursive procedure works for the two geometric problems.
The two cut polynomials need not agree. -/
theorem simultaneous_solver :
    ∃ f : Input →. Cut × ℤ, Partrec f ∧
      ∀ (P Q : Problem), ∃ (a : P.K) (b : Q.K) (u v : Input) (e d : Cut) (C D : ℤ),
        P.Encoded a u ∧ Q.Encoded b v ∧
        (e,C) ∈ f u ∧ (d,D) ∈ f v ∧ 0 < C ∧ 0 < D ∧
        P.Solved a e C ∧ Q.Solved b d D := by
  obtain ⟨f,hf,hs⟩ := solve_correct
  refine ⟨f,hf,?_⟩
  intro P Q
  obtain ⟨a,u,hu⟩ := coverage P
  obtain ⟨b,v,hv⟩ := coverage Q
  obtain ⟨e,C,he,hC,hP⟩ := hs u P a hu
  obtain ⟨d,D,hd,hD,hQ⟩ := hs v Q b hv
  exact ⟨a,b,u,v,e,d,C,D,hu,hv,he,hd,hC,hD,hP,hQ⟩

end Q474
