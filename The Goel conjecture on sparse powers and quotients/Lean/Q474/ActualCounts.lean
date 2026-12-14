import Q474.AssembleMass

open OAI.NumberTheory.Transcendence.Arith Finset
open scoped NumberField Classical
namespace Q474
noncomputable section
variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]

def coeffError (c : ι → K) (v : Place K) := v.weight * Real.log (coefficientBound c v)

theorem coeffError_nonneg (c : ι → K) (v : Place K) : 0 ≤ coeffError c v := by
  unfold coeffError
  apply mul_nonneg v.weight_pos.le
  apply Real.log_nonneg
  apply one_le_mul_of_one_le_of_one_le _ (v.one_le_abvMax_elim (Set.finite_range c))
  split_ifs
  · exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  · exact le_rfl

omit [Nonempty ι] in
theorem coeffError_finite (c : ι → K) : Function.HasFiniteSupport (coeffError c) := by
  let d : Option ι → K := fun o => Option.elim o 1 c
  have hs := Place.hasFiniteSupport_log_abvMax (Set.finite_range d)
  have hi := Set.finite_range (Place.inf : NumberField.InfinitePlace K → Place K)
  refine (hi.union hs).subset ?_
  intro v hv
  cases v with
  | inf w => exact Or.inl ⟨w,rfl⟩
  | fin w =>
    right
    intro hz
    apply hv
    change Real.log ((Place.fin w).abvMax d) = 0 at hz
    simp only [coeffError,coefficientBound,Place.not_isInf_fin, if_false, one_mul]
    exact mul_eq_zero_of_right _ hz

omit [Nonempty ι] in
theorem finite_coeffBound (c : ι → K) (v : FinPlace K)
    (h : ∀ i, v.abv (c i) ≤ 1) : coefficientBound c (.fin v) = 1 := by
  simp only [coefficientBound,Place.not_isInf_fin,if_false,one_mul]
  apply le_antisymm _ ((Place.fin v).one_le_abvMax_elim (Set.finite_range c))
  apply Place.abvMax_le _ zero_le_one
  rintro (_|i)
  · simp
  · exact h i

def evaluatedCounts {n : ℕ} (V : Finset (FinPlace K))
    (σ : Fin n → Type) [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    (x c : ∀ i, σ i → K) (loss : ℝ)
    (hx : ∀ i, x i ≠ 0)
    (hz : ∀ i, ∑ j, c i j * x i j ≠ 0)
    (hc : ∀ v ∈ V, ∀ i j, v.abv (c i j) ≤ 1)
    (hm : ∀ v ∈ V, ∀ i, (Place.fin v).abvMax (x i) = 1)
    (hg : ∑ i, absoluteHeight (x i) ≤ radical V (fun i => ∑ j, c i j * x i j) + loss)
    (hgap : ∀ i, 2 * (loss + ∑ j, localCost (coeffError (c j))) < absoluteHeight (x i)) :
    Arithmetic.BranchCounts (𝓞 K) K n := by
  refine branchCounts V _ σ x (fun i => coeffError (c i)) loss hz
    (fun i => coeffError_nonneg (c i)) (fun i => coeffError_finite (c i))
    (fun i v => corrected_mass_nonneg (c i) (x i) v (hx i) (hz i)) ?_ ?_ hm hg hgap
  · intro v hv i
    have h := linear_bound (c i) (x i) (Place.fin v)
    rw [finite_coeffBound (c i) v (hc v hv i), hm v hv i, one_mul, Place.abv_fin] at h
    exact (v.abv_le_one_iff _).mp h
  · intro v hv i
    rw [coeffError, finite_coeffBound (c i) v (hc v hv i), Real.log_one, mul_zero]

end
end Q474
