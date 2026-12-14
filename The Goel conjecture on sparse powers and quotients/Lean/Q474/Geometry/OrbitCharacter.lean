import Q474.Geometry.StratumEquation

/-! Exact character evaluation and the two alternatives for a stratum. -/

open AlgebraicGeometry CategoryTheory

namespace Q474.Geometry

variable {K α κ : Type} [Field K] [CharZero K] [Fintype α] [Fintype κ]
    {W : Scheme.{0}}

theorem orbit_character_value (f : Option α → W.Rawˣ)
    (g : α → K) (w : Option α → ℤ) (m : ℕ) (hm : 0 < m) (z : W.pt K)
    (ht : z.eval (f none).val = m)
    (hg : ∀ i, z.eval (f (some i)).val = g i ^ m) :
    z.eval (sectionCharacter f w).val =
      ((m : K) ^ (w none).toNat / (m : K) ^ (-w none).toNat) *
        (∏ i, g i ^ w (some i)) ^ m := by
  have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he : (m : K) ^ (w none) =
      (m : K) ^ (w none).toNat / (m : K) ^ (-w none).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hn]
    congr 1
    omega
  rw [sectionCharacter_value, Fintype.prod_option, ht, he, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [hg i]
  cases w (some i) with
  | ofNat a =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, Nat.mul_comm]
  | negSucc a =>
    rw [zpow_negSucc, zpow_negSucc, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem stratum_character_cases [IsIntegral W] (ρ : W ⟶ Sp K)
    (f : Option α → W.Rawˣ) (hf : ∀ i w, W.RegAt w (f i).val)
    (g : α → K) (_hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m)) :
    letI := ρ.spFn.toAlgebra
    let I := genericEquations K (fun i => W.atGen (f i).val)
    I ≠ ⊥ → ∀ e : minimalDifferenceLattice I ≃ₗ[ℤ] (κ → ℤ),
    (∃ B : ℕ, ∀ m : ℕ, 0 < m → ∀ z : W.pt K,
      ρ.pt z = Sp.pt (RingHom.id K) → z.eval (f none).val = m → m ≤ B) ∨
    ∃ (j : κ) (u : K) (a b : ℕ), Function.Injective (fun m : ℕ => u ^ m) ∧
      ∀ m : ℕ, 0 < m → ∀ z : W.pt K, z.eval (f none).val = m →
        (∀ i, z.eval (f (some i)).val = g i ^ m) →
        z.eval (quotientUnits e f j).val = ((m : K)^a / (m : K)^b) * u^m := by
  let _ := ρ.spFn.toAlgebra
  intro I hi e
  let w := fun j => (e.symm (Pi.basisFun ℤ κ j)).val
  by_cases h : ∀ j i, w j (some i) = 0
  · exact Or.inl (pure_time_stratum_bound ρ f hf hi e h)
  · push Not at h
    obtain ⟨j, i, hji⟩ := h
    have hn : (fun i => w j (some i)) ≠ 0 := fun h => hji (congrFun h i)
    exact Or.inr ⟨j, _, _, _, hind _ hn, orbit_character_value f g (w j)⟩

end Q474.Geometry
