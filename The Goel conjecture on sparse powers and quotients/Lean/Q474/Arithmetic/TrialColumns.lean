import Q474.Arithmetic.LinearCertificate
import Q474.Arithmetic.ListDivision
import Q474.Arithmetic.ListSupport

/-! Trial columns evaluated at strictly positive indices. -/
namespace Q474.Arithmetic
noncomputable section
variable {K : Type*} [Field K]

def tailValues (F : List (K × Polynomial K)) (m : ℕ) := evalTermList F (m + 1)

def column (G : List (K × Polynomial K)) (x : K) (j m : ℕ) :=
  tailValues G m * (((m + 1 : ℕ) : K) ^ j * x ^ (m + 1))

def QuotientFamily (G : List (K × Polynomial K)) : Submodule K (ℕ → K) where
  carrier := {u | ∃ H : List (K × Polynomial K), ∀ m, u m = tailValues G m * tailValues H m}
  zero_mem' := ⟨[], fun m => by simp [tailValues, evalTermList]⟩
  add_mem' := by
    rintro f g ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨A ++ B, fun m => ?_⟩
    rw [Pi.add_apply, hA, hB, ← mul_add]
    exact congrArg (tailValues G m * ·) (evalTermList_append A B (m + 1)).symm
  smul_mem' := by
    rintro a f ⟨A,hA⟩
    refine ⟨A.map fun z => (z.1, Polynomial.C a * z.2), fun m => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hA, mul_left_comm]
    apply congrArg (tailValues G m * ·)
    simp only [tailValues, evalTermList, List.map_map, Function.comp_def, Polynomial.eval_mul,
      Polynomial.eval_C, List.sum_map_mul_left, mul_assoc]

theorem column_mem (G : List (K × Polynomial K)) (x : K) (j : ℕ) :
    column G x j ∈ QuotientFamily G := by
  refine ⟨[(x, Polynomial.X ^ j)], fun m => ?_⟩
  simp [column, tailValues, evalTermList]

def Rejects (F G : List (K × Polynomial K)) (T : List K) (d : ℕ) (s : List (ℕ × K)) :=
  sample s (tailValues F) ≠ 0 ∧
    ∀ x ∈ T, ∀ j ∈ List.range (d + 1), sample s (column G x j) = 0

theorem rejection (F G : List (K × Polynomial K)) (T : List K) (d : ℕ)
    (h : ¬ ∃ H, ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList H m) :
    ∃ s, Rejects F G T d s := by
  have hn : tailValues F ∉ QuotientFamily G := by
    rintro ⟨H,hH⟩
    apply h
    refine ⟨H, fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ k => exact hH k
  let cols := T.flatMap fun x => (List.range (d + 1)).map (column G x)
  have hc : ∀ f ∈ cols, f ∈ QuotientFamily G := by
    intro f hf
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact column_mem G x j
  obtain ⟨s, hs, ht⟩ := separate_columns _ cols hc _ hn
  exact ⟨s, hs, fun x hx j hj =>
    ht _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨j,hj,rfl⟩⟩)⟩

theorem sample_sum {ι : Type*} (s : List (ℕ × K)) (S : Finset ι) (f : ι → ℕ → K) :
    sample s (∑ i ∈ S, f i) = ∑ i ∈ S, sample s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, sample_zero]
  | @insert i S h ih => rw [Finset.sum_insert h, Finset.sum_insert h, sample_add, ih]

theorem rejects_excludes {Γ : Type*} [CommGroup Γ]
    (χ : Γ →* K) (H : MonoidAlgebra (Polynomial K) Γ)
    (F G : List (K × Polynomial K)) (T : List K) (d : ℕ) (s : List (ℕ × K))
    (hs : Rejects F G T d s)
    (ht : ∀ i ∈ H.coeff.support, χ i ∈ T)
    (hd : ∀ i ∈ H.coeff.support, (H.coeff i).natDegree ≤ d)
    (he : ∀ m ≥ 1, evalTermList F m = evalTermList G m * recurrenceEval χ m H) : False := by
  have heq : tailValues F =
      ∑ i ∈ H.coeff.support, ∑ j ∈ Finset.range ((H.coeff i).natDegree + 1),
        (H.coeff i).coeff j • column G (χ i) j := by
    funext m
    rw [tailValues, he _ (Nat.succ_pos _), recurrence_expansion, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, column, tailValues]
    rw [mul_assoc ((H.coeff i).coeff j), mul_left_comm (evalTermList G (m + 1))]
  apply hs.1
  rw [heq, sample_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [sample_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j ∈ List.range (d + 1) :=
    List.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (Nat.succ_le_succ (hd i hi)))
  rw [sample_smul, hs.2 _ (ht _ hi) j hj', mul_zero]

end
end Q474.Arithmetic
