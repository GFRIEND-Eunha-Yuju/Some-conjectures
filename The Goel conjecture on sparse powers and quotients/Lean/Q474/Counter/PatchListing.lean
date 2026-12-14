import Q474.Counter.PatchCodes

open Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
open scoped Classical
namespace Q474.Counter

variable {K α : Type} [Field K] [Fintype α] {n : ℕ}

def PatchListing (g : α → K) (p : Fin n → AddMonoidAlgebra K (Option α → ℤ))
    (xs : List K) : Prop :=
  (∀ i ∈ Finset.univ, g i ∈ xs) ∧ (Finset.univ : Finset α).card ≤ xs.length ∧
  (∀ i ∈ Finset.univ, ∀ u ∈ (p i).coeff.support, (p i).coeff u ∈ xs) ∧
    ∑ i, (p i).coeff.support.card ≤ xs.length

theorem patchListing_exists (g : α → K) (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) :
    ∃ xs, PatchListing g p xs := by
  let rows := List.ofFn fun i => (p i).coeff.support.toList.map (p i).coeff
  let roots := (Finset.univ : Finset α).toList.map g
  let pad := List.replicate (∑ i, (p i).coeff.support.card) (0 : K)
  refine ⟨roots ++ (rows.flatten ++ pad),?_,?_,?_,?_⟩
  · intro i hi
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)
  · simp only [roots,List.length_append,List.length_map,Finset.length_toList]
    exact Nat.le_add_right _ _
  · intro i _ u hu
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatten.mpr ⟨_,(List.mem_ofFn' _ _).mpr ⟨i,rfl⟩,
      List.mem_map.mpr ⟨u,Finset.mem_toList.mpr hu,rfl⟩⟩))
  · simp only [List.length_append,pad,List.length_replicate]
    omega

set_option maxHeartbeats 1400000 in
theorem effective_patchListing :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ
      INPUT (g : α → K) (n : ℕ) (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)),
      FIND xs : List K, PatchListing g p xs) := by
  eff_intro' α K g n p
  eff_search
  · exact patchListing_exists g p
  · eff
  · eff_intro xs
    eff_apply can_semi_of_decide
    unfold PatchListing
    eff

def timeBudget (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) : ℕ :=
  ∑ i, ∑ u ∈ (p i).coeff.support, (u none).natAbs

theorem timeBudget_correct (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (i : Fin n) :
    (∑ u : ↥(p i).coeff.support, (u.val none).natAbs) ≤ timeBudget p := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    ∑ u ∈ (p j).coeff.support, (u none).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact (Finset.sum_attach (p i).coeff.support (fun u => (u none).natAbs)).le

theorem effective_timeBudget :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ
      INPUT (n : ℕ) (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)), getE (timeBudget p)) := by
  eff_intro' α K n p
  unfold timeBudget
  eff

end Q474.Counter

