import Q474.Geometry.SolverWord

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers

namespace Q474.Geometry
noncomputable section
set_option synthInstance.maxSize 3000

def solverRun : Input →. Cut × ℤ := Solvers.solve_correct.choose

theorem solverRun_correct (u : Input) (P : Solvers.Problem) (a : P.K)
    (h : P.Encoded a u) :
    ∃ e C, (e,C) ∈ solverRun u ∧ 0 < C ∧ P.Solved a e C :=
  Solvers.solve_correct.choose_spec.2 u P a h

set_option maxHeartbeats 2000000 in
theorem effective_solver_run :
    Can (INPUT u : Input, ALL _ : ∃ (P : Solvers.Problem) (a : P.K), P.Encoded a u,
      FIND v : Cut × ℤ, v ∈ solverRun u) := by
  apply can_iff_partrec.mpr
  refine ⟨solverRun, Solvers.solve_correct.choose_spec.1, ?_⟩
  rintro u ⟨P,a,hu⟩
  obtain ⟨e,C,h,_⟩ := solverRun_correct u P a hu
  exact ⟨(e,C),h,h⟩

variable {α K : Type} [Fintype α] [Field K] [NumberField K]

def solverWitness (s : List (MvPolynomial (Bool × Option α) K))
    (a : K) (u E : List Poly) (r n : ℕ) (input : Input) : Prop :=
  ∃ v ∈ solverRun input, ∃ z : (Fin n → Option α → ℤ) × Fin n × MvPolynomial (Bool × Option α) K,
    wordTest s a u E v.1.2 r z.1 z.2.1 z.2.2

theorem solverWitness_iff (s : List (MvPolynomial (Bool × Option α) K))
    (a : K) (u E : List Poly) (r n : ℕ) (input : Input)
    {v : Cut × ℤ} (hv : v ∈ solverRun input) :
    solverWitness s a u E r n input ↔
      ∃ z : (Fin n → Option α → ℤ) × Fin n × MvPolynomial (Bool × Option α) K,
        wordTest s a u E v.1.2 r z.1 z.2.1 z.2.2 := by
  constructor
  · rintro ⟨w,hw,h⟩
    rwa [Part.mem_unique hv hw]
  · exact fun h => ⟨v,hv,h⟩

set_option maxHeartbeats 2400000 in
theorem semi_solverWitness :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ
      INPUT (s : List (MvPolynomial (Bool × Option α) K)) (a : K) (u E : List Poly)
        (r n : ℕ) (input : Input),
      ALL _ : ∃ (P : Solvers.Problem) (b : P.K), P.Encoded b input,
      semi (solverWitness s a u E r n input)) := by
  eff_intro' α K s a u E r n input h
  eff_obtain v hv := effective_solver_run input h
  · eff
  rw [solverWitness_iff _ _ _ _ _ _ _ hv]
  eff_have : enumerate (MvPolynomial (Bool × Option α) K)
  · eff_change enumerate (AddMonoidAlgebra K ((Bool × Option α) →₀ ℕ))
    eff
  eff_apply can_semi_exists
  · eff
  eff_intro z
  eff_apply semi_wordTest α K s a u E v.1.2 r n z.1 z.2.1 z.2.2 <;> eff

theorem solverWitness.of_graph (s : List (MvPolynomial (Bool × Option α) K))
    (a : K) (u E : List Poly) (r n : ℕ) (input : Input)
    {P : Solvers.Problem} (b : P.K) (hu : P.Encoded b input)
    (g : α → K) (w : Fin n → Option α → ℤ) (j : Fin n)
    (hinj : Function.Injective (fun m : ℕ => (∏ l, g l ^ w j (some l)) ^ m))
    (hopen : ∀ e C, 0 < C → P.Solved b e C →
      ∃ d, torusGraphOpen s a u E e.2 r (fun l => torusWord K (w l)) d) :
    solverWitness s a u E r n input := by
  obtain ⟨e,C,hm,hC,hs⟩ := solverRun_correct input P b hu
  obtain ⟨d,hd⟩ := hopen e C hC hs
  exact ⟨(e,C),hm,(w,j,d),wordTest.of_graph g hinj hd⟩

theorem solverWitness.of_nonempty (s : List (MvPolynomial (Bool × Option α) K))
    (a : K) (u E : List Poly) (r n : ℕ) (input : Input)
    (P : Solvers.Problem) (b : P.K) (hu : P.Encoded b input)
    (Q : Patch P.π) (hQ : P.patches = [Q])
    (g : α → K) (w : Fin n → Option α → ℤ) (j : Fin n)
    (hinj : Function.Injective (fun m : ℕ => (∏ l, g l ^ w j (some l)) ^ m))
    (hopen : ∀ cut, (Q.outside b cut : Set P.X).Nonempty →
      ∃ d, torusGraphOpen s a u E cut r (fun l => torusWord K (w l)) d) :
    solverWitness s a u E r n input := by
  refine solverWitness.of_graph s a u E r n input b hu g w j hinj ?_
  rintro e C _ ⟨p,hi,_,hne,_⟩
  rw [hQ] at hi
  have eq : p = Q := List.mem_singleton.mp (List.mem_of_getElem? hi)
  subst p
  apply hopen
  change (Q.outside b e.2 : Set P.X)ᶜ ≠ Set.univ at hne
  exact Set.nonempty_iff_ne_empty.mpr (fun h => hne (by rw [h, Set.compl_empty]))

end
end Q474.Geometry
