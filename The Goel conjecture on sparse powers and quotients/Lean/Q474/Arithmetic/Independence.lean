import Q474.Arithmetic.Shift
import Q474.Arithmetic.Tail
import Q474.Arithmetic.Evaluation
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Independence on a tail via generalized eigenspaces of the shift. -/
namespace Q474.Arithmetic
open scoped BigOperators
open Module

variable {K ι Γ : Type*} [Field K]

def forwardShift : Module.End K (ℕ → K) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem killed_tail {a : K} {f : ℕ → K} (h : ShiftKilled a f) (M : ℕ) :
    (fun n => f (M + n)) ∈ (forwardShift (K := K)).genEigenspace a ⊤ := by
  obtain ⟨d, hd⟩ := h
  apply Module.End.mem_genEigenspace_top.mpr
  refine ⟨d, ?_⟩
  rw [LinearMap.mem_ker, Module.End.pow_apply]
  have hiter (k : ℕ) :
      (shiftDiff a)^[k] (fun n => f (M + n)) =
        (fun n => ((shiftDiff a)^[k] f) (M + n)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rfl
  change (shiftDiff a)^[d] (fun n => f (M + n)) = 0
  rw [hiter, hd]
  rfl

theorem independent_killed_tail (s : Finset ι) (b : ι → K)
    (hb : Function.Injective b) (f : ι → ℕ → K) (hf : ∀ i ∈ s, ShiftKilled (b i) (f i))
    (M : ℕ) (hs : ∀ n ≥ M, ∑ i ∈ s, f i n = 0) :
    ∀ i ∈ s, ∀ n ≥ M, f i n = 0 := by
  classical
  let g : ι → ℕ → K := fun i n => f i (M + n)
  have hz : ∑ i ∈ s, g i = 0 := by
    funext n
    rw [Finset.sum_apply]
    exact hs _ (Nat.le_add_right M n)
  let V : ι → Submodule K (ℕ → K) :=
    fun i => (forwardShift (K := K)).genEigenspace (b i) ⊤
  have hind : iSupIndep V :=
    ((forwardShift (K := K)).independent_genEigenspace ⊤).comp hb
  have hg (j : ι) (hj : j ∈ s) : g j ∈ V j := killed_tail (hf j hj) M
  intro i hi n hn
  have hsum : ∑ j ∈ s.erase i, g j ∈ (⨆ j, ⨆ _ : j ≠ i, V j) := by
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hle : V j ≤ ⨆ l, ⨆ _ : l ≠ i, V l :=
      le_iSup_of_le j (le_iSup_of_le hne le_rfl)
    exact hle (hg j hjs)
  have heq : g i = -∑ j ∈ s.erase i, g j :=
    eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase s g hi).trans hz)
  have hmem : g i ∈ (⨆ j, ⨆ _ : j ≠ i, V j) := by
    rw [heq]
    exact Submodule.neg_mem _ hsum
  have hz' : g i = 0 := Submodule.disjoint_def.mp (hind i) (g i) (hg i hi) hmem
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact congrFun hz' k

variable [CharZero K]

theorem independent_polynomial_exponential (s : Finset ι) (b : ι → K)
    (hb : Function.Injective b) (hne : ∀ i, b i ≠ 0)
    (P : ι → Polynomial K) (M : ℕ)
    (hs : ∀ n : ℕ, M ≤ n → ∑ i ∈ s, (P i).eval (n : K) * b i ^ n = 0) :
    ∀ i ∈ s, P i = 0 := by
  have h := independent_killed_tail s b hb
    (fun i n => (P i).eval (n : K) * b i ^ n)
    (fun i _ => polynomial_shiftKilled (b i) (P i)) M hs
  exact fun i hi => polynomial_exponential_tail_zero (hne i) (P i) M (h i hi)

variable [CommGroup Γ]

theorem recurrence_zero_of_tail (χ : Γ →* K) (hχ : Function.Injective χ)
    (P : MonoidAlgebra (Polynomial K) Γ) (M : ℕ)
    (h : ∀ m ≥ M, recurrenceEval χ m P = 0) : P = 0 := by
  have hne (i : Γ) : χ i ≠ 0 := by
    intro hz
    have hh := congrArg χ (mul_inv_cancel i)
    rw [map_mul, hz, zero_mul, map_one] at hh
    exact zero_ne_one hh
  have hs := independent_polynomial_exponential P.coeff.support χ hχ hne
    (fun i => P.coeff i) M (fun m hm => (recurrence_expansion χ m P).symm.trans (h m hm))
  apply MonoidAlgebra.coeff_eq_zero.mp
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ P.coeff.support
  · exact hs i hi
  · exact Finsupp.notMem_support_iff.mp hi

theorem recurrence_eq_of_tail (χ : Γ →* K) (hχ : Function.Injective χ)
    (P Q : MonoidAlgebra (Polynomial K) Γ) (M : ℕ)
    (h : ∀ m ≥ M, recurrenceEval χ m P = recurrenceEval χ m Q) : P = Q := by
  apply sub_eq_zero.mp
  apply recurrence_zero_of_tail χ hχ _ M
  intro m hm
  rw [map_sub, h m hm, sub_self]

end Q474.Arithmetic
