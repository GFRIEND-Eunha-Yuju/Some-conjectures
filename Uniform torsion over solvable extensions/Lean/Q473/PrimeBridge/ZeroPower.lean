import Q473.PrimeBridge.Main

namespace Q473.PrimeBridge

/-- The zero-fold power has trivial Tate lattice and trivial reduction.
Its quotient data require only that the degree bound be positive. -/
theorem quotientData_zero_power {p : ℕ} [Fact p.Prime] {σ N : Type}
    [Fintype σ] [Fintype N] (A : σ → Matrix N N ℤ) (C : ℕ) (hc : 0 < C)
    (W : Submodule (ZMod p) (Fin 0 × N → ZMod p)) : QuotientData A C W := by
  haveI : Subsingleton (Fin 0 × N → ℤ_[p]) :=
    ⟨fun _ _ => funext fun i => Fin.elim0 i.1⟩
  refine ⟨LinearMap.id, LinearMap.id, LinearMap.id, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Subsingleton.elim _ _
  · intro y
    exact Subsingleton.elim _ _
  · rw [pow_zero]
    exact Nat.card_unique
  · rw [pow_zero]
    exact hc
  · intro x
    constructor
    · intro _
      have hzero : (fun i => PadicInt.toZMod (x i)) = (0 : Fin 0 × N → ZMod p) :=
        funext fun i => Fin.elim0 i.1
      rw [hzero]
      exact W.zero_mem
    · intro _
      exact Subsingleton.elim _ _
  · intro x
    exact Subsingleton.elim _ _

end Q473.PrimeBridge
