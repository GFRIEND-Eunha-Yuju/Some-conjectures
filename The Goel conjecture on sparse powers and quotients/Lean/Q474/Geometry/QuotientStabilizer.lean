import Q474.Geometry.CharacterKernel
import Q474.Geometry.FiniteStabilizer
import Q474.Geometry.MinimalSupport

/-! The translation stabilizer of a Laurent zero locus via minimal equations. -/

namespace Q474.Geometry

variable {K κ ι : Type*} [Field K] [Fintype κ]

/-- All Laurent equations vanishing on the given zero set over K. -/
def torusVanishingSpace (I : Submodule K ((κ → ℤ) →₀ K)) :
    Submodule K ((κ → ℤ) →₀ K) where
  carrier := {p | ∀ x ∈ torusZeros I, Finsupp.linearCombination K (torusCharacter x) p = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro p q hp hq x hx
    rw [map_add, hp x hx, hq x hx, add_zero]
  smul_mem' := by
    intro c p hp x hx
    rw [map_smul, hp x hx, smul_zero]

theorem pointOnWeights_value (z : κ → Kˣ) (u : κ → ℤ) :
    ((pointOnWeights z u).toMul : K) = torusCharacter z u := by
  change ((∏ j, z j ^ u j : Kˣ) : K) = ∏ j, (z j : K) ^ u j
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem torusCharacter_product (z x : κ → Kˣ) :
    torusCharacter (fun j => z j * x j) =
      fun u => torusCharacter z u * torusCharacter x u := by
  funext u
  simp only [torusCharacter, Units.val_mul, mul_zpow, Finset.prod_mul_distrib]

theorem diagonalOperator_coeff {α : Type*} (a : α → K) (p : α →₀ K) (u : α) :
    diagonalOperator a p u = a u * p u := by
  classical
  rw [diagonalOperator_expansion, Finset.sum_apply', Finset.sum_eq_single u]
  · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
  · intro v _ hv
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hv), smul_zero]
  · intro hu
    have hp : p u = 0 := not_ne_iff.mp fun h => hu (Finsupp.mem_support_iff.mpr h)
    simp [hp]

theorem MinimalSupport.diagonal_constant {α : Type*} {V : Submodule K (α →₀ K)}
    {p : α →₀ K} (hp : MinimalSupport V p) (a : α → K)
    (ha : diagonalOperator a p ∈ V) {u v : α}
    (hu : u ∈ p.support) (hv : v ∈ p.support) : a u = a v := by
  have hsub : (diagonalOperator a p).support ⊆ p.support := by
    intro w hw
    apply Finsupp.mem_support_iff.mpr
    intro h
    apply Finsupp.mem_support_iff.mp hw
    rw [diagonalOperator_coeff, h, mul_zero]
  have hprop := hp.eq_smul_of_support_subset _ ha hsub v hv
  have he := DFunLike.congr_fun hprop u
  rw [diagonalOperator_coeff, Finsupp.smul_apply, smul_eq_mul, diagonalOperator_coeff,
    mul_div_cancel_right₀ _ (Finsupp.mem_support_iff.mp hv)] at he
  exact mul_right_cancel₀ (Finsupp.mem_support_iff.mp hu) he

theorem torusStabilizer_translate_equation {I : Submodule K ((κ → ℤ) →₀ K)}
    {z : κ → Kˣ} (hz : z ∈ torusStabilizer I)
    {p : (κ → ℤ) →₀ K} (hp : p ∈ torusVanishingSpace I) :
    diagonalOperator (torusCharacter z) p ∈ torusVanishingSpace I := by
  intro x hx
  rw [evaluate_diagonal, ← torusCharacter_product]
  exact hp _ ((hz x).2 hx)

/-- For each minimal equation, translations in the stabilizer act by a
single scalar on all its monomials. -/
theorem torusStabilizer_constant_on_support {I : Submodule K ((κ → ℤ) →₀ K)}
    {z : κ → Kˣ} (hz : z ∈ torusStabilizer I)
    {p : (κ → ℤ) →₀ K} (hp : MinimalSupport (torusVanishingSpace I) p)
    {u v : κ → ℤ} (hu : u ∈ p.support) (hv : v ∈ p.support) :
    pointOnWeights z u = pointOnWeights z v := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [pointOnWeights_value, pointOnWeights_value]
  exact hp.diagonal_constant _ (torusStabilizer_translate_equation hz hp.1) hu hv

/-- A family of minimal vanishing equations suffices, provided that its
within-equation differences generate the full lattice after saturation. -/
theorem torusStabilizer_finite_of_minimal_supports
    (I : Submodule K ((κ → ℤ) →₀ K)) (P : ι → ((κ → ℤ) →₀ K))
    (hP : ∀ i, MinimalSupport (torusVanishingSpace I) (P i))
    (hfull : characterSaturation (supportDifferenceLattice (fun i => (P i).support)) = ⊤) :
    (torusStabilizer I).Finite := by
  apply finite_of_support_relations _ hfull
  intro z hz i u hu v hv
  exact torusStabilizer_constant_on_support hz (hP i) hu hv

theorem no_euler_of_minimal_supports [CharZero K]
    (I : Submodule K ((κ → ℤ) →₀ K)) (P : ι → ((κ → ℤ) →₀ K))
    (hP : ∀ i, MinimalSupport (torusVanishingSpace I) (P i))
    (hfull : characterSaturation (supportDifferenceLattice (fun i => (P i).support)) = ⊤)
    (v : κ → ℤ)
    (h : ∀ p ∈ I, diagonalOperator (fun u => ((∑ j, v j * u j : ℤ) : K)) p ∈ I) :
    v = 0 :=
  finiteStabilizer_no_euler I (torusStabilizer_finite_of_minimal_supports I P hP hfull) v h

end Q474.Geometry
