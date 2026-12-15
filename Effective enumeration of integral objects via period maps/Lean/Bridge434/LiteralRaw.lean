import JacGenerator
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations
import OAI.NumberTheory.EffectiveVojta.SolverTheorems

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {L : X.Line} {m : ℕ} {v : Fin m → X.Raw}

theorem raw_list_of_scale (h : L.Generates v) {F : Type} [Field F] (y : X.pt F)
    (β : F) (xs : List F) (p : Fin m → Poly)
    (he : ∃ c : F, c ≠ 0 ∧ ∀ j, (p j).eval β xs = c * y.eval (v j)) :
    (List.ofFn p).map (fun q => q.eval β xs) ∈ (rawGenerator h).valueLists y := by
  obtain ⟨c, hc, he⟩ := he
  rw [rawGenerator_valueLists_eq, List.map_ofFn]
  refine ⟨Units.mk0 c hc, ?_⟩
  exact congrArg (List.ofFn (n := m)) (funext he)

theorem literal_raw_realizes (h : L.Generates v) (P : Patch π) (α : K) (p : Fin m → Poly)
    (he : ∀ {F : Type} [Field F] [Algebra K F] (y : X.pt F),
      π.pt y = Sp.pt (algebraMap K F) → y.support ∈ P.U →
      ∃ c : F, c ≠ 0 ∧ ∀ j, (p j).eval (algebraMap K F α) (P.coord y) = c * y.eval (v j)) :
    (rawGenerator h).Realizes (𝟙 X) P α (Recipe.literal [] (List.ofFn p)) := by
  intro F _ _ y hy hu
  simp only [Scheme.pt.pt_id] at hy hu ⊢
  have hv := raw_list_of_scale h y _ _ p (he y hy hu)
  refine ⟨⟨(List.ofFn p).map (fun q => q.eval (algebraMap K F α) (P.coord y)), ?_⟩, ?_⟩
  · rw [Recipe.mem_eval_literal]
    simp
  · intro ys hys
    rw [Recipe.mem_eval_literal] at hys
    simp at hys
    subst ys
    simpa only [List.map_ofFn] using hv

#print axioms literal_raw_realizes

end Q478.External
