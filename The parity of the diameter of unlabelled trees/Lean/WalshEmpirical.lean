import Mathlib

open MeasureTheory
open scoped ENNReal

namespace Walsh
noncomputable section
variable {α β X : Type*} [MeasurableSpace X]

private def atoms (S : Finset α) (g : α → X) : Measure X :=
  ∑ x ∈ S, Measure.dirac (g x)

private theorem mass_atoms (S : Finset α) (g : α → X) :
    atoms S g Set.univ = (S.card : ℝ≥0∞) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [atoms]
  | @insert x S hx ih =>
    unfold atoms at *
    rw [Finset.sum_insert hx, add_apply, ih, Finset.card_insert_of_notMem hx]
    simp [add_comm]

/-- Uniform law on the codes, followed by the map g.
The value z is used only for empty classes. -/
def emp (S : Finset α) (g : α → X) (z : X) : ProbabilityMeasure X :=
  if hs : S.Nonempty then
    ⟨(S.card : ℝ≥0∞)⁻¹ • atoms S g, ⟨by
      rw [smul_apply, smul_eq_mul, mass_atoms]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_pos.ne') (by simp)⟩⟩
  else ⟨Measure.dirac z, inferInstance⟩

def emp₂ (S : Finset α) (T : Finset β) (g : α → X) (h : β → X) (z : X) :
    ProbabilityMeasure X := emp (S.disjSum T) (Sum.elim g h) z

variable [MeasurableSingletonClass X]

private theorem atoms_integral (S : Finset α) (g : α → X) (f : X → ℝ) :
    Integrable f (atoms S g) ∧ (∫ y, f y ∂atoms S g) = ∑ x ∈ S, f (g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [atoms]
  | @insert x S hx ih =>
    have h : Integrable f (Measure.dirac (g x)) := integrable_dirac (by simp)
    unfold atoms at *
    rw [Finset.sum_insert hx, Finset.sum_insert hx, integral_add_measure h ih.1,
      integral_dirac, ih.2]
    exact ⟨h.add_measure ih.1,rfl⟩

theorem integral_emp (S : Finset α) (g : α → X) (z : X) (f : X → ℝ) (hs : S.Nonempty) :
    (∫ y, f y ∂(emp S g z : Measure X)) = (∑ x ∈ S, f (g x)) / (S.card : ℝ) := by
  erw [emp, dite_eq_left hs]
  change (∫ y, f y ∂((S.card:ℝ≥0∞)⁻¹ • atoms S g)) = _
  rw [integral_smul_measure, (atoms_integral S g f).2]
  simp [div_eq_inv_mul]

theorem integral_emp₂ (S : Finset α) (T : Finset β) (g : α → X) (h : β → X) (z : X)
    (f : X → ℝ) (hs : S.Nonempty) :
    (∫ y, f y ∂(emp₂ S T g h z : Measure X)) =
      ((∑ x ∈ S, f (g x)) + (∑ x ∈ T, f (h x))) / ((S.card : ℝ) + T.card) := by
  have hne : (S.disjSum T).Nonempty := by
    obtain ⟨x,hx⟩ := hs
    exact ⟨Sum.inl x, by simp [hx]⟩
  rw [emp₂, integral_emp _ _ _ _ hne, Finset.sum_disjSum, Finset.card_disjSum, Nat.cast_add]
  rfl
end
end Walsh
