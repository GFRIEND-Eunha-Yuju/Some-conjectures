import PositiveProjectedCode

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe

def connectedFormula {m k : ℕ} (P : Fin m → Projected.Code qbar (Fin k)) : Prop :=
  ∀ c : Fin m → Bool,
    (∃ i x, c i = true ∧ Projected.formula ℂ (P i) x) →
    (∃ i x, c i = false ∧ Projected.formula ℂ (P i) x) →
    ∃ i j x, c i = true ∧ c j = false ∧
      Projected.formula ℂ (P i) x ∧ Projected.formula ℂ (P j) x

@[effect] theorem can_projected_inhabited :
    Can (INPUT k : ℕ, INPUT P : Projected.Code qbar (Fin k),
      getE (∃ x, Projected.formula ℂ P x)) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro k P
  eff_apply esa.decide
  esa_eff

@[effect] theorem can_projected_intersects :
    Can (INPUT k : ℕ, INPUT P Q : Projected.Code qbar (Fin k),
      getE (∃ x, Projected.formula ℂ P x ∧ Projected.formula ℂ Q x)) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro k P Q
  eff_apply esa.decide
  esa_eff

@[effect] theorem can_connected_formula :
    Can (INPUT m k : ℕ, INPUT P : Fin m → Projected.Code qbar (Fin k),
      getE (connectedFormula P)) := by
  eff_intro m k P
  unfold connectedFormula
  simp only [exists_and_left]
  eff

#print axioms can_connected_formula
end
end Positive
