import PositiveProjectionTransfer

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

@[effect] theorem esa_sum_elim_complex [ESABase] :
    Can (ECODE D, ALL (ι κ : Type) [ERep ι] [ERep κ],
      ALL f : D → ι → ℂ, (INPUT i, esa (fun x => f x i)) ⟶ₑ
      ALL g : D → κ → ℂ, (INPUT j, esa (fun x => g x j)) ⟶ₑ
      INPUT a : ι ⊕ κ, esa (fun x => Sum.elim (f x) (g x) a)) := by
  eff_intro D _ ι κ _ _ f hf g hg a
  eff_destruct! a with [i] [j]
  · simp only [Sum.elim_inl]
    eff_apply hf
    eff
  · simp only [Sum.elim_inr]
    eff_apply hg
    eff

@[effect] theorem esa_equations [ESABase] :
    Can (ECODE D, ALL (ι : Type) [ERep ι],
      ALL f : D → ι → ℂ, (INPUT i, esa (fun x => f x i)) ⟶ₑ
      INPUT l : List (MvPolynomial ι qbar),
      esa (fun x => ∀ p ∈ l, aeval (f x) p = 0)) := by
  eff_intro D _ ι _ f hf
  eff_list_induction p l ih
  · simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
    esa_eff
  simp only [List.forall_mem_cons]
  esa_eff

theorem can_projection :
    Can (INPUT n : ℕ, INPUT m : ℕ,
      INPUT l : List (MvPolynomial (Fin n ⊕ Fin m) qbar),
      getE (∀ x : Fin n → qbar, ∃ y : Fin m → qbar,
        ∀ p ∈ l, aeval (Sum.elim x y) p = 0)) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro n m l
  rw [projection_iff]
  eff_apply esa.decide
  esa_eff

#print axioms can_projection
end Positive
