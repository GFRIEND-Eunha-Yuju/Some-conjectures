import Q472.Univariate.Readout

/-!
Sections 5–6. Search for a rational linear functional reading a specified
coefficient. The program takes the rational coefficient vectors as input.
Only its termination proof uses linear independence.
-/

namespace Q472.Univariate.ReaderSearch

variable {r D : ℕ}

def candidate (r n : ℕ) : Fin r → ℚ :=
  let v := (Encodable.decode (α := Fin r → ℤ × ℕ) n).getD (fun _ => (0, 1))
  fun j => ((v j).1 : ℚ) / ((v j).2 : ℚ)

theorem candidate_surjective (w : Fin r → ℚ) : ∃ n, candidate r n = w := by
  refine ⟨Encodable.encode (fun j : Fin r => ((w j).num, (w j).den)), ?_⟩
  funext j
  simp [candidate, Encodable.encodek, Rat.num_div_den]

variable (c : Fin (D + 1) → Fin r → ℚ) (i : Fin (D + 1))

def check (w : Fin r → ℚ) : Bool :=
  decide (∀ k, (∑ j, w j * c k j) = if k = i then 1 else 0)

theorem exists_code (hlin : LinearIndependent ℚ c) :
    ∃ n, check c i (candidate r n) = true := by
  obtain ⟨L, hL⟩ := Q472.Linear.Duals.exists_reader hlin i
  obtain ⟨n, hn⟩ := candidate_surjective
    (fun j : Fin r => L (fun l => if j = l then 1 else 0))
  refine ⟨n, ?_⟩
  rw [hn, check]
  apply decide_eq_true
  intro k
  rw [Readout.weighted_coordinates L (c k)]
  have h := hL (fun l => if k = l then 1 else 0)
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at h
  · simpa using h
  · intro l _ hl
    simp [Ne.symm hl]

def search (hlin : LinearIndependent ℚ c) : Fin r → ℚ :=
  candidate r (Nat.find (exists_code c i hlin))

theorem search_correct (hlin : LinearIndependent ℚ c) (k : Fin (D + 1)) :
    (∑ j, search c i hlin j * c k j) = if k = i then 1 else 0 := by
  have h : check c i (search c i hlin) = true := Nat.find_spec (exists_code c i hlin)
  unfold check at h
  exact (of_decide_eq_true h) k

theorem weighted_eval (P : Fin r → Polynomial ℚ) (hdeg : ∀ j, (P j).natDegree ≤ D)
    (w : Fin r → ℚ)
    (hw : ∀ k : Fin (D + 1), (∑ j, w j * (P j).coeff k.val) = if k = i then 1 else 0)
    (t : ℚ) : (∑ j, w j * (P j).eval t) = t ^ i.val := by
  calc
    _ = ∑ j, ∑ k : Fin (D + 1), w j * (P j).coeff k.val * t ^ k.val := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.eval_eq_sum_range' (p := P j) (n := D + 1)
          (Nat.lt_succ_of_le (hdeg j)),
        Finset.sum_range (fun k : ℕ => (P j).coeff k * t ^ k), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact (mul_assoc _ _ _).symm
    _ = ∑ k : Fin (D + 1), (∑ j, w j * (P j).coeff k.val) * t ^ k.val := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
    _ = t ^ i.val := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [hw i, ite_eq_left rfl, one_mul]
      · intro k _ hki
        rw [hw k, ite_eq_right hki, zero_mul]

theorem readout_correct (P : Fin r → Polynomial ℚ) (hD : 1 ≤ D)
    (hdeg : ∀ j, (P j).natDegree ≤ D)
    (hlin : LinearIndependent ℚ (fun k : Fin (D + 1) => fun j : Fin r => (P j).coeff k.val))
    (t : ℚ) :
    (∑ j, search (fun k : Fin (D + 1) => fun l : Fin r => (P l).coeff k.val)
      ⟨1, Nat.lt_succ_of_le hD⟩ hlin j * (P j).eval t) = t := by
  simpa only [pow_one] using
    weighted_eval ⟨1, Nat.lt_succ_of_le hD⟩ P hdeg _
      (search_correct _ ⟨1, Nat.lt_succ_of_le hD⟩ hlin) t

end Q472.Univariate.ReaderSearch
