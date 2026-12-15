import PositiveProjectedCode
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 22000000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def coverFormula (F : Type) [Field F] [Algebra qbar F] {k r n m l : ℕ}
    (P : Projected.Code qbar (Fin k ⊕ Fin r))
    (H : Fin m → Projected.Code qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
    (C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) qbar) : Prop :=
  ∀ x, ∃ Y : Fin m → F, Y ≠ 0 ∧ ∀ i, Y i ≠ 0 → ∀ y, Projected.formula F P (Sum.elim x y) →
    ∃ u v, Projected.formula F (H i) (Sum.elim x (Sum.elim y (Sum.elim u v))) ∧
    ∃ L : Fin l → F, L ≠ 0 ∧ ∀ (s : Bool) j a, (if s then u j else v j) * L a =
      ∑ b, aeval (Sum.elim x (fun z => Y z / Y i)) (C i s j a b) * L b

theorem can_cover_formula :
    Can (INPUT k r n m l : ℕ,
      INPUT P : Projected.Code qbar (Fin k ⊕ Fin r),
      INPUT H : Fin m → Projected.Code qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n),
      INPUT C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) qbar,
      getE (coverFormula ℂ P H C)) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro k r n m l P H C
  unfold coverFormula
  simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte]
  eff_apply esa.decide
  esa_eff

#print axioms can_cover_formula
end
end Positive
