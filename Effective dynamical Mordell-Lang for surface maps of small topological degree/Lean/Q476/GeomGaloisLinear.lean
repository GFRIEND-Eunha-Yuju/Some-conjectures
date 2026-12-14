import Mathlib

/-!
# Q476. Linear descent using all Galois conjugates

Eliminating one coordinate preserves every conjugate relation.
If the projected sum were nonzero, division by that sum would then
put every weight in the ground field, where linearity applies directly.
-/

namespace Q476.GeomGaloisLinear

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι]

private theorem base_weights (a : ι → L) (c : ι → K) (T : L →ₗ[K] K)
    (h : ∑ i, a i * algebraMap K L (c i) = 0) :
    ∑ i, algebraMap K L (T (a i)) * algebraMap K L (c i) = 0 := by
  have hlin : ∑ i, c i • a i = 0 := by
    simpa only [Algebra.smul_def, mul_comm] using h
  have ht : ∑ i, c i * T (a i) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg T hlin
  simpa only [map_sum, map_mul, map_zero, mul_comm] using congrArg (algebraMap K L) ht

private theorem sum_difference (b w : ι → L) (σ : L ≃ₐ[K] L) (j : ι) :
    ∑ i, b i * (w j * σ (w i) - σ (w j) * w i) =
      w j * (∑ i, b i * σ (w i)) - σ (w j) * (∑ i, b i * w i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The statement holds for an arbitrary Galois extension, possibly infinite. -/
theorem descend_galois [IsGalois K L] (a w : ι → L) (T : L →ₗ[K] K)
    (h : ∀ σ : L ≃ₐ[K] L, ∑ i, σ (a i) * w i = 0) :
    ∑ i, algebraMap K L (T (a i)) * w i = 0 := by
  classical
  suffices aux : ∀ s : Finset ι, ∀ x : ι → L, (∀ i, i ∉ s → x i = 0) →
      (∀ σ : L ≃ₐ[K] L, ∑ i, σ (a i) * x i = 0) →
      ∑ i, algebraMap K L (T (a i)) * x i = 0 from
    aux Finset.univ w (by simp) h
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro x hx hxrel
    by_contra hne
    let z := ∑ i, algebraMap K L (T (a i)) * x i
    have hz : z ≠ 0 := hne
    have fixed (j : ι) : ∃ c : K, algebraMap K L c = x j / z := by
      change x j / z ∈ Set.range (algebraMap K L)
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) _).mpr
      intro σ
      by_cases hj : j ∈ s
      · let v : ι → L := fun i => x j * σ (x i) - σ (x j) * x i
        have hv (i : ι) (hi : i ∉ s.erase j) : v i = 0 := by
          by_cases hij : i = j
          · subst i
            simp [v, mul_comm]
          · have hi' : i ∉ s := fun hmem => hi (Finset.mem_erase.mpr ⟨hij, hmem⟩)
            simp [v, hx i hi']
        have hvrel (τ : L ≃ₐ[K] L) : ∑ i, τ (a i) * v i = 0 := by
          have hconj : ∑ i, τ (a i) * σ (x i) = 0 := by
            simpa only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
              AlgEquiv.apply_symm_apply] using congrArg σ (hxrel (τ.trans σ.symm))
          calc
            _ = x j * (∑ i, τ (a i) * σ (x i)) - σ (x j) * (∑ i, τ (a i) * x i) :=
              sum_difference (fun i => τ (a i)) x σ j
            _ = 0 := by rw [hconj, hxrel τ, mul_zero, mul_zero, sub_zero]
        have hvzero := ih (s.erase j) (Finset.erase_ssubset hj) v hv hvrel
        have hσz : σ z = ∑ i, algebraMap K L (T (a i)) * σ (x i) := by
          simp only [z, map_sum, map_mul, AlgEquiv.commutes]
        have heq : x j * σ z - σ (x j) * z = 0 := by
          rw [hσz]
          exact (sum_difference (fun i => algebraMap K L (T (a i))) x σ j).symm.trans hvzero
        have hσne : σ z ≠ 0 := fun hzero => hz (σ.injective (hzero.trans (map_zero σ).symm))
        rw [map_div₀, div_eq_div_iff hσne hz]
        exact (sub_eq_zero.mp heq).symm
      · simp [hx j hj]
    choose c hc using fixed
    have hid := hxrel (AlgEquiv.refl : L ≃ₐ[K] L)
    change ∑ i, a i * x i = 0 at hid
    have hbase : ∑ i, a i * algebraMap K L (c i) = 0 := by
      simp only [hc, ← mul_div_assoc, ← Finset.sum_div, hid, zero_div]
    have hfinal := base_weights a c T hbase
    simp only [hc, ← mul_div_assoc, ← Finset.sum_div] at hfinal
    change z / z = 0 at hfinal
    exact one_ne_zero ((div_self hz).symm.trans hfinal)

/-- Apply a ground-field linear functional to the coefficients of a relation
that holds for every conjugate of those coefficients. -/
theorem descend [CharZero K] [IsAlgClosure K L] (a w : ι → L) (T : L →ₗ[K] K)
    (h : ∀ σ : L ≃ₐ[K] L, ∑ i, σ (a i) * w i = 0) :
    ∑ i, algebraMap K L (T (a i)) * w i = 0 :=
  descend_galois a w T h

end Q476.GeomGaloisLinear
