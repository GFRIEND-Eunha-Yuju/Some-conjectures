import Q473.PolarBridge.Descent

namespace Q473.PolarBridge

open Q473.Polar

variable {M : Type*} [AddCommGroup M] {n : ℕ}

private theorem zero_term_of_sum_zero {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (h : ∑ i, a i = 0) (i : ι) : a i = 0 := by
  have hle : a i ≤ ∑ j, a j :=
    Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
  exact le_antisymm (hle.trans h.le) (Nat.zero_le _)

private theorem square_parallelogram (x y : ℤ) :
    ((x + y) ^ 2).toNat + ((x - y) ^ 2).toNat =
      2 * (x ^ 2).toNat + 2 * (y ^ 2).toNat := by
  have h (z : ℤ) : ((z ^ 2).toNat : ℤ) = z ^ 2 := Int.toNat_of_nonneg (sq_nonneg z)
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h]
  ring

/-- Squared length in a chosen integral basis. -/
def coordinateNormSq (e : M ≃+ (Fin n → ℤ)) (x : M) : ℕ :=
  ∑ i, ((e x i) ^ 2).toNat

theorem coordinateNormSq_zero (e : M ≃+ (Fin n → ℤ)) (x : M) :
    coordinateNormSq e x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    apply e.injective
    rw [map_zero]
    funext i
    have hi := zero_term_of_sum_zero (fun j => ((e x j) ^ 2).toNat) hx i
    have hs : e x i ^ 2 = 0 := by
      rw [← Int.toNat_of_nonneg (sq_nonneg (e x i)), hi, Nat.cast_zero]
    exact sq_eq_zero_iff.mp hs
  · rintro rfl
    simp [coordinateNormSq]

theorem coordinateNormSq_parallelogram (e : M ≃+ (Fin n → ℤ)) (x y : M) :
    coordinateNormSq e (x + y) + coordinateNormSq e (x - y) =
      2 * coordinateNormSq e x + 2 * coordinateNormSq e y := by
  unfold coordinateNormSq
  rw [map_add, map_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => square_parallelogram (e x i) (e y i)

section Orbit

variable (Γ : Type*) [Group Γ] [Fintype Γ] [DistribMulAction Γ M]

/-- The sum over the finite polarization-preserving group is integral.
No division by its order is needed. -/
def integralNormSq (e : M ≃+ (Fin n → ℤ)) (x : M) : ℕ :=
  ∑ γ : Γ, coordinateNormSq e (γ • x)

theorem integralNormSq_zero (e : M ≃+ (Fin n → ℤ)) (x : M) :
    integralNormSq Γ e x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h := zero_term_of_sum_zero (fun γ : Γ => coordinateNormSq e (γ • x)) hx 1
    rw [one_smul] at h
    exact (coordinateNormSq_zero e x).mp h
  · rintro rfl
    simp [integralNormSq, coordinateNormSq]

theorem integralNormSq_parallelogram (e : M ≃+ (Fin n → ℤ)) (x y : M) :
    integralNormSq Γ e (x + y) + integralNormSq Γ e (x - y) =
      2 * integralNormSq Γ e x + 2 * integralNormSq Γ e y := by
  unfold integralNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro γ _
  rw [smul_add, smul_sub]
  exact coordinateNormSq_parallelogram e (γ • x) (γ • y)

theorem integralNormSq_invariant (e : M ≃+ (Fin n → ℤ)) (δ : Γ) (x : M) :
    integralNormSq Γ e (δ • x) = integralNormSq Γ e x := by
  unfold integralNormSq
  refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ ?_
  intro γ
  change coordinateNormSq e (γ • δ • x) = coordinateNormSq e ((γ * δ) • x)
  rw [mul_smul]

end Orbit

variable {P u : ℕ} {G H L I : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup L]

/-- The target polarized automorphism group acts on its integral homology.
The composite of the conjugate isomorphism with the inverse of the original
one belongs to that group. This supplies all metric inputs for descent. -/
theorem marked_iso_fixed_of_finite_automorphisms
    (p q : PolarPrime P) (Z : G →+ G) (hN : ∀ x : G, (3 : ℕ) ^ u • x = 0)
    (α : H ≃+ (G × G)) (ρ : I → (L ≃+ M)) (f conjugate : I)
    (hu : 0 < u) (faithful : Function.Injective ρ)
    (σ : G ≃+ G) (hZ : ∀ x, σ (Z x) = Z (σ x))
    (F : (G × G) → (G × G))
    (marking : ∀ z, F ((levelChange p Z hN).symm (α z)) =
      (levelChange q Z hN).symm (α z))
    (source : L →+ (G × G)) (target : M →+ (G × G))
    (kernel : ∀ y, target y = 0 → ∃ z, y = (3 : ℕ) ^ u • z)
    (Γ : Type*) [Group Γ] [Finite Γ] [DistribMulAction Γ M]
    (e : M ≃+ (Fin n → ℤ)) (hrel : ∃ γ : Γ, ∀ x, ρ conjugate x = γ • ρ f x)
    (reduction : ∀ x, target (ρ f x) = F (source x))
    (conjugation : ∀ x, target (ρ conjugate x) =
      blockAction σ (F ((blockAction σ).symm (source x)))) :
    conjugate = f := by
  letI : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨γ, hγ⟩ := hrel
  have hiso (x : L) : integralNormSq Γ e (ρ conjugate x) = integralNormSq Γ e (ρ f x) := by
    rw [hγ, integralNormSq_invariant]
  let D : MarkedDescentData p q Z hN α ρ f conjugate :=
    { positive := hu
      faithful := faithful
      σ := σ
      rational := hZ
      F := F
      marking := marking
      source := source
      target := target
      kernel := kernel
      normSq := integralNormSq Γ e
      definite := integralNormSq_zero Γ e
      parallelogram := integralNormSq_parallelogram Γ e
      isometry := hiso
      reduction := reduction
      conjugation := conjugation }
  exact D.fixed

end Q473.PolarBridge
