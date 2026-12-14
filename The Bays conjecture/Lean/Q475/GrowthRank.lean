import Mathlib

namespace Q475

/-- Equal rank implies torsion of the quotient of two nested integral lattices. -/
theorem exists_smul_mem_of_finrank_eq {n : ℕ} {L K : Submodule ℤ (Fin n → ℤ)}
    (hKL : K ≤ L) (hdim : Module.finrank ℤ K = Module.finrank ℤ L)
    {v : Fin n → ℤ} (hv : v ∈ L) : ∃ a : ℤ, a ≠ 0 ∧ a • v ∈ K := by
  let N := K.comap L.subtype
  have hN : Module.finrank ℤ N = Module.finrank ℤ L := by
    rw [← Submodule.finrank_map_subtype_eq L N]
    dsimp only [N]
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hKL, hdim]
  have hzero : Module.finrank ℤ (L ⧸ N) = 0 := by
    have h := N.finrank_quotient_add_finrank
    rw [hN] at h
    exact Nat.add_right_cancel (h.trans (zero_add _).symm)
  obtain ⟨a, ha, he⟩ := (Module.finrank_eq_zero_iff.mp hzero) (N.mkQ ⟨v, hv⟩)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  exact ⟨a, ha, he⟩

end Q475
