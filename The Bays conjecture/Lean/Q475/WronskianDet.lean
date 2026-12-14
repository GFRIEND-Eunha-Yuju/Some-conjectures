import Mathlib

namespace Q475

/-- A single finitely generated space contains determinants of every order
up to the given bound. The zeroth power includes the empty determinant. -/
theorem fg_determinants {K F : Type*} [Field K] [Field F] [Algebra K F]
    (V : Submodule K F) (hV : V.FG) (N : ℕ) :
    ∃ U : Submodule K F, U.FG ∧ ∀ n ≤ N, ∀ B : Matrix (Fin n) (Fin n) F,
      (∀ i j, B i j ∈ V) → B.det ∈ U := by
  refine ⟨(Finset.range (N + 1)).sup (fun n => V ^ n),
    Submodule.fg_finset_sup _ _ (fun n _ => hV.pow n), ?_⟩
  intro n hn B hB
  have hle : V ^ n ≤ (Finset.range (N + 1)).sup (fun m => V ^ m) :=
    Finset.le_sup (f := fun m => V ^ m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  apply hle
  rw [Matrix.det_apply]
  refine (V ^ n).sum_mem fun σ _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  refine (V ^ n).smul_mem _ ?_
  have hprod (s : Finset (Fin n)) : (∏ i ∈ s, B (σ i) i) ∈ V ^ s.card := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.card_empty, pow_zero]
      exact Submodule.one_le.mp le_rfl
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      exact Submodule.mul_mem_mul (hB (σ i) i) ih
  simpa only [Finset.card_univ, Fintype.card_fin] using hprod Finset.univ

end Q475
