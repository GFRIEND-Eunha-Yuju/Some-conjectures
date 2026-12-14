import Q472.FieldModel.RowSearch
import Q472.Spectrum.Independent
import Q472.Linear.Duals

/-!
Existence of a row accepted by the coefficient search. A row targeting a
missing root or a position outside its chain vanishes on all the chains.
-/

namespace Q472.FieldModel.RowExistence

variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

theorem exists_row (T : Matrix ι ι K) (s : Finset K) (x : K → ι → K) (d : K → ℕ)
    (hterm : ∀ b ∈ s, b ≠ 0 ∧ ((T.toLin' - b • 1) ^ d b) (x b) ≠ 0 ∧
      ((T.toLin' - b • 1) ^ (d b + 1)) (x b) = 0)
    (a : K) (r : ℕ) : ∃ row, RowSearch.check T s x d a r row = true := by
  have hind := Q472.Spectrum.Independent.independent T.toLin' (fun j : ↥s => j.val)
    (fun j => x j.val) (fun j => d j.val) Subtype.val_injective
    (fun j => (hterm j.val j.property).2.1)
    (fun j => (hterm j.val j.property).2.2)
  obtain ⟨L, hL⟩ := Q472.Linear.Duals.exists_functional hind
    (fun p => if p.2.val = r then (if p.1.val = a then 1 else 0) else 0)
  let row : ι → K := fun l => L (fun j => if j = l then 1 else 0)
  have hrow (v : ι → K) : (∑ l, row l * v l) = L v := by
    have he : v = ∑ l : ι, v l • (fun j => if j = l then (1 : K) else 0) := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = L (∑ l : ι, v l • (fun j => if j = l then (1 : K) else 0)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [map_smul, smul_eq_mul, mul_comm] <;> rfl
      _ = L v := congrArg L he.symm
  refine ⟨row, (RowSearch.check_iff T s x d a r row).mpr ?_⟩
  intro b hb u
  rw [hrow (Q472.Spectrum.Verify.chain T b (x b) u.val), Q472.Spectrum.Verify.chain_eq]
  exact hL ⟨⟨b, hb⟩, u⟩

end Q472.FieldModel.RowExistence
