import Q473.DepthBridge.FiniteModels

namespace Q473.DepthBridge

open Q473.Limit
open scoped Pointwise

/-- At rank zero the lattice and all its quotients are trivial, so the
isogeny data have index one at every depth. -/
theorem isogenyData_zero_rank {p : ℕ} [Fact p.Prime]
    {N σ : Type} [Fintype N] [Fintype σ] (A : σ → Matrix N N ℤ)
    (W : Submodule ℚ_[p] (Fin 0 × N → ℚ_[p])) (k : ℕ) :
    HasIsogenyData A (thickening (padicLattice p (Fin 0 × N)) W (p : ℚ_[p]) k) k 1 := by
  have hInt : Subsingleton (Fin 0 × N → ℤ_[p]) := by
    refine ⟨fun x y => ?_⟩
    funext i
    exact Fin.elim0 i.1
  have hRat : Subsingleton (Fin 0 × N → ℚ_[p]) := by
    refine ⟨fun x y => ?_⟩
    funext i
    exact Fin.elim0 i.1
  have hquot (L : Submodule ℤ_[p] (Fin 0 × N → ℤ_[p])) :
      Subsingleton ((Fin 0 × N → ℤ_[p]) ⧸ L) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨v, rfl⟩ := L.mkQ_surjective x
    obtain ⟨w, rfl⟩ := L.mkQ_surjective y
    exact congrArg L.mkQ (Subsingleton.elim v w)
  refine ⟨0, 0, 0, 0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    ?_, ?_, ?_, fun _ => Subsingleton.elim _ _⟩
  · rw [pow_zero]
    exact @Nat.card_unique _ inferInstance (hquot _)
  · exact (pow_zero p).le
  · intro x
    refine ⟨fun _ => ?_, fun _ => @Subsingleton.elim _ (hquot _) _ _⟩
    have hzero : (0 : Fin 0 × N → ℚ_[p]) ∈ padicLattice p (Fin 0 × N) :=
      (mem_padicLattice_iff p (Fin 0 × N) _).mpr (fun i => Fin.elim0 i.1)
    rw [thickening, Set.mem_preimage]
    exact Set.mem_add.mpr ⟨0, ⟨W.zero_mem, hzero⟩,
      (p : ℚ_[p]) ^ k • (0 : Fin 0 × N → ℚ_[p]), ⟨0, hzero, rfl⟩,
      Subsingleton.elim _ _⟩

end Q473.DepthBridge
