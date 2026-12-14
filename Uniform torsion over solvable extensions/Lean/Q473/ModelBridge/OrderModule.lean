import Q473.ModelBridge.SimpleData

/-! Intertwining an integral order on the homology of a simple factor.

Choose denominators once. A common cancellation lemma checks the same
formula with every denominator and is reused for addition and multiplication.
Keeping this argument over abstract rings avoids repeated reductions of
endomorphism actions. The remaining step uses the tower law twice, then
checks that the resulting linear equivalence restricts to the given action.
-/

noncomputable section
namespace Q473.ModelBridge
open Q473.Variety

private theorem cancel_multiple {T : Type} [Ring T] [Module ℚ T]
    {m : ℕ} (hm : 0 < m) {x y : T} (h : m • x = m • y) : x = y := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  calc
    x = (m : ℚ)⁻¹ • (m : ℚ) • x := (inv_smul_smul₀ hm' x).symm
    _ = y := by rw [h, inv_smul_smul₀ hm']

/-- Extend an integral action by clearing denominators in the source.
The codomain need only be uniquely divisible as an additive group. -/
theorem extend_order_action {O D T : Type} [Ring O] [Ring D] [Ring T] [Module ℚ T]
    (ι : O →+* D) (hi : Function.Injective ι)
    (den : ∀ x : D, ∃ n : ℕ, 0 < n ∧ ∃ r : O, ι r = (n : D) * x)
    (ρ : O →+* T) : ∃ φ : D →+* T, ∀ r, φ (ι r) = ρ r := by
  choose n hn a ha using den
  have rep (x : D) : ι (a x) = n x • x := by rw [nsmul_eq_mul, ha]
  let f (x : D) : T := (n x : ℚ)⁻¹ • ρ (a x)
  have selected (x : D) : n x • f x = ρ (a x) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr (hn x).ne' : (n x : ℚ) ≠ 0) _
  have unique {x : D} {y : T} {m : ℕ} (hm : 0 < m) (r : O)
      (hr : ι r = m • x) (hy : ρ r = m • y) : f x = y := by
    have he : m • a x = n x • r := by
      apply hi
      rw [map_nsmul, map_nsmul, rep, hr, smul_comm m (n x) x]
    apply cancel_multiple (hn x)
    apply cancel_multiple hm
    rw [selected, ← map_nsmul, he, map_nsmul, hy, smul_comm (n x) m y]
  have extOrder (r : O) : f (ι r) = ρ r :=
    unique Nat.one_pos r (one_smul ℕ _).symm (one_smul ℕ _).symm
  refine ⟨{ toFun := f
            map_zero' := by simpa only [map_zero] using extOrder 0
            map_one' := by simpa only [map_one] using extOrder 1
            map_add' := ?_
            map_mul' := ?_ }, extOrder⟩
  · intro x y
    refine unique (Nat.mul_pos (hn x) (hn y)) (a x * a y) ?_ ?_
    · rw [map_mul, rep, rep, smul_mul_assoc, mul_smul_comm, smul_smul]
    · rw [map_mul, ← selected, ← selected, smul_mul_assoc, mul_smul_comm, smul_smul]
  · intro x y
    refine unique (Nat.mul_pos (hn x) (hn y)) (n y • a x + n x • a y) ?_ ?_
    · rw [map_add, map_nsmul, map_nsmul, rep, rep, smul_smul, smul_smul,
        Nat.mul_comm (n y) (n x), smul_add]
    · rw [map_add, map_nsmul, map_nsmul, ← selected, ← selected,
        smul_smul, smul_smul, Nat.mul_comm (n y) (n x), smul_add]

/-- Two rational realizations of the order on spaces of the same dimension
are isomorphic, since their extensions are free over the same division ring. -/
theorem order_module_equiv {K : Type} [Field K] {A : AbelianVariety K}
    (X : SimpleData A) {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (ρ : X.O →+* Module.End ℚ W) (h : Module.finrank ℚ W = 2 * X.B.dim) :
    ∃ e : W ≃ₗ[ℚ] X.V, ∀ r : X.O, ∀ x : W, e (ρ r x) = X.ι r • e x := by
  obtain ⟨φ, hφ⟩ := extend_order_action X.ι X.injective X.den ρ
  letI : Module X.D W := Module.compHom W φ
  letI : Module.Finite X.D W := Module.Finite.of_restrictScalars_finite ℚ X.D W
  letI : Module.Finite ℚ X.D := Module.Finite.trans X.F X.D
  have hd : 0 < Module.finrank ℚ X.D :=
    (Module.finrank_pos_iff_of_free ℚ X.D).mpr inferInstance
  have dim : Module.finrank X.D W = Module.finrank X.D X.V := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [Module.finrank_mul_finrank, Module.finrank_mul_finrank, h, X.homology]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq dim
  refine ⟨e.restrictScalars ℚ, ?_⟩
  intro r x
  change e (ρ r x) = X.ι r • e x
  rw [← hφ]
  exact map_smul e (X.ι r) x

end Q473.ModelBridge

