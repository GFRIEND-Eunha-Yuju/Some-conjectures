import Q474.Geometry.QuotientStabilizer

/-! Euler stability on an arbitrary coefficient subspace in characteristic zero. -/

namespace Q474.Geometry

variable {K M κ ι : Type*} [Field K] [CharZero K]

/-- A character-lattice linear form preserving a family of minimal equations
annihilates the saturation of their differences. -/
theorem minimal_euler_annihilates_saturation [AddCommGroup M]
    (I : Submodule K (M →₀ K)) (P : ι → M →₀ K)
    (hP : ∀ i, MinimalSupport I (P i)) (χ : M →ₗ[ℤ] K)
    (h : ∀ i, diagonalOperator χ (P i) ∈ I) :
    characterSaturation (supportDifferenceLattice (fun i => (P i).support)) ≤
      LinearMap.ker χ := by
  have hker : supportDifferenceLattice (fun i => (P i).support) ≤ LinearMap.ker χ := by
    apply (supportDifferenceLattice_le_ker_iff _ _).2
    intro i u hu v hv
    exact (hP i).diagonal_constant χ (h i) hu hv
  intro u hu
  obtain ⟨n, hn, hnu⟩ := (mem_characterSaturation _ _).1 hu
  have he : χ (n • u) = 0 := LinearMap.mem_ker.mp (hker hnu)
  rw [map_smul, zsmul_eq_mul] at he
  exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr hn))

variable [Fintype κ]

/-- Full saturation rules out even a field-valued Euler direction.
It suffices to check the diagonal operator on the selected equations. -/
theorem minimal_euler_field_eq_zero (I : Submodule K ((κ → ℤ) →₀ K))
    (P : ι → ((κ → ℤ) →₀ K)) (hP : ∀ i, MinimalSupport I (P i))
    (hfull : characterSaturation (supportDifferenceLattice (fun i => (P i).support)) = ⊤)
    (w : κ → K)
    (h : ∀ i, diagonalOperator (fun u : κ → ℤ => ∑ j, w j * (u j : K)) (P i) ∈ I) :
    w = 0 := by
  classical
  let χ : (κ → ℤ) →ₗ[ℤ] K := AddMonoidHom.toIntLinearMap
    { toFun := fun u : κ → ℤ => ∑ j, w j * (u j : K)
      map_zero' := by simp
      map_add' := by
        intro u v
        simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib] }
  have hker := minimal_euler_annihilates_saturation I P hP χ h
  rw [hfull] at hker
  funext i
  have he : χ (fun j => if j = i then 1 else 0) = 0 :=
    LinearMap.mem_ker.mp (hker Submodule.mem_top)
  change (∑ j, w j * ((if j = i then (1 : ℤ) else 0 : ℤ) : K)) = 0 at he
  rw [Finset.sum_eq_single i] at he
  · simpa using he
  · intro j _ hji
    simp [hji]
  · simp

/-- The integral Euler obstruction for a Laurent ideal viewed as a linear
subspace, or for any linear subspace with the same support hypotheses. -/
theorem no_euler_of_full_difference_lattice
    (I : Submodule K ((κ → ℤ) →₀ K)) (P : ι → ((κ → ℤ) →₀ K))
    (hP : ∀ i, MinimalSupport I (P i))
    (hfull : characterSaturation (supportDifferenceLattice (fun i => (P i).support)) = ⊤)
    (w : κ → ℤ)
    (h : ∀ p ∈ I, diagonalOperator (fun u => ((∑ j, w j * u j : ℤ) : K)) p ∈ I) :
    w = 0 := by
  have hw : (fun j => (w j : K)) = 0 := by
    apply minimal_euler_field_eq_zero I P hP hfull
    intro i
    simpa only [Int.cast_sum, Int.cast_mul] using h (P i) (hP i).1
  funext i
  exact Int.cast_eq_zero.mp (show (w i : K) = 0 from congrFun hw i)

end Q474.Geometry
