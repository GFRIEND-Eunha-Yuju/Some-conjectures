import Q472.Spectrum.Verify

/-!
Search for a linear functional reading one specified chain position.
Existence justifies termination of the search through encoded rows.
-/

namespace Q472.FieldModel.RowSearch

variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
variable (T : Matrix ι ι K) (s : Finset K) (x : K → ι → K)
  (d : K → ℕ) (a : K) (r : ℕ)

private def checkRoot (row : ι → K) (b : K) : Bool :=
  (List.range (d b + 1)).all fun u : ℕ =>
    decide ((∑ l, row l * Q472.Spectrum.Verify.chain T b (x b) u l) =
      if u = r then (if b = a then 1 else 0) else 0)

def check (row : ι → K) : Bool :=
  decide (∀ b ∈ s, checkRoot T x d a r row b = true)

theorem check_iff (row : ι → K) :
    check T s x d a r row = true ↔ ∀ b ∈ s, ∀ u : Fin (d b + 1),
      (∑ l, row l * Q472.Spectrum.Verify.chain T b (x b) u.val l) =
        if u.val = r then (if b = a then 1 else 0) else 0 := by
  rw [check, decide_eq_true_eq]
  simp only [checkRoot, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h b hb u
    exact h b hb u.val u.isLt
  · intro h b hb u hu
    exact h b hb ⟨u, hu⟩

variable [Encodable (ι → K)]

private theorem exists_code (h : ∃ row, check T s x d a r row = true) :
    ∃ n : ℕ, check T s x d a r ((Encodable.decode n : Option (ι → K)).getD 0) = true := by
  obtain ⟨row, hrow⟩ := h
  refine ⟨Encodable.encode row, ?_⟩
  rw [Encodable.encodek]
  exact hrow

def find (h : ∃ row, check T s x d a r row = true) : ι → K :=
  (Encodable.decode (Nat.find (exists_code T s x d a r h)) : Option (ι → K)).getD 0

theorem find_spec (h : ∃ row, check T s x d a r row = true) :
    check T s x d a r (find T s x d a r h) = true :=
  Nat.find_spec (exists_code T s x d a r h)

end Q472.FieldModel.RowSearch
