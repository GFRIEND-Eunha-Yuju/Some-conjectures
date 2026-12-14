import Q474.Arithmetic.SupportProduct

/-! The local estimate for an actual factored recurrence. The coefficients
are evaluated in the time variable first, so their cost can depend on m. -/
open OAI.NumberTheory.Transcendence.Arith Finset
namespace Q474.Arithmetic
noncomputable section
variable {K : Type*} {Γ : Type} [Field K] [NumberField K] [CommGroup Γ]

def supportPowers (χ : Γ →* K) (P : MonoidAlgebra (Polynomial K) Γ) (m : ℕ)
    (i : P.coeff.support) : K := χ i.val ^ m

def supportValues (P : MonoidAlgebra (Polynomial K) Γ) (m : ℕ)
    (i : P.coeff.support) : K := (P.coeff i.val).eval (m : K)

omit [NumberField K] in
theorem support_evaluation (χ : Γ →* K) (P : MonoidAlgebra (Polynomial K) Γ) (m : ℕ) :
    ∑ i, supportValues P m i * supportPowers χ P m i = recurrenceEval χ m P := by
  rw [recurrence_expansion]
  exact sum_attach P.coeff.support (fun i => (P.coeff i).eval (m : K) * χ i ^ m)

/-- One omitted finite place, including arbitrary factor multiplicities. -/
theorem product_estimate (χ : Γ →* K) {n : ℕ}
    (F : Fin n → MonoidAlgebra (Polynomial K) Γ) (e : Fin n → ℕ)
    (D : ℕ) (hD : ∀ i, e i ≤ D) (γ : Γ)
    (hγ : γ ∈ (∏ i, F i ^ e i).coeff.support) (m : ℕ)
    (V : Finset (FinPlace K)) (w : FinPlace K) (hw : w ∉ V) (loss : ℝ)
    (hz : ∀ i, recurrenceEval χ m (F i) ≠ 0)
    (hc : ∀ v ∈ V, ∀ i j, v.abv (supportValues (F i) m j) ≤ 1)
    (hm : ∀ v ∈ V, ∀ i, (Place.fin v).abvMax (supportPowers χ (F i) m) = 1)
    (hg : ∑ i, absoluteHeight (supportPowers χ (F i) m) ≤
      radical V (fun i => recurrenceEval χ m (F i)) + loss) :
    (Place.fin w).weight *
      (Real.log (w.abv (χ γ)) * m - Real.log (w.abv (recurrenceEval χ m (∏ i, F i ^ e i)))) ≤
        (D : ℝ) * (loss + ∑ i, localCost (coeffError (supportValues (F i) m))) := by
  classical
  let ι (i : Fin n) := ↥((F i).coeff.support)
  let x (i : Fin n) := supportPowers χ (F i) m
  let c (i : Fin n) := supportValues (F i) m
  have he (i : Fin n) : ∑ j, c i j * x i j = recurrenceEval χ m (F i) :=
    support_evaluation χ (F i) m
  have hn (i : Fin n) : ∑ j, c i j * x i j ≠ 0 := by rw [he]; exact hz i
  have : ∀ i, Nonempty (ι i) := by
    intro i
    by_contra h
    apply hn i
    exact sum_eq_zero fun j _ => (h ⟨j⟩).elim
  have hx (i : Fin n) : x i ≠ 0 := by
    intro h
    apply hn i
    simp [h]
  have hu := support_abv_max χ (.fin w) m F e ι x
    (fun i a ha => ⟨⟨a, ha⟩, rfl⟩) γ hγ
  have hh := product_mass_comparison (.fin w) ι x
    (fun i => recurrenceEval χ m (F i)) hz e _ hu
  have hv := omitted_mass_products V w hw ι x c loss hx hn hc hm
    (by rw [funext he]; exact hg) e D hD
  rw [map_prod]
  simp only [map_pow]
  simp only [Place.abv_fin] at hh
  refine hh.trans (le_trans (le_of_eq (sum_congr rfl ?_)) hv)
  intro i _
  rw [he]

end
end Q474.Arithmetic
