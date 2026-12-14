import Q474.Geometry.Characters
import Q474.Geometry.FiniteStabilizer
import Mathlib.Tactic.Ring

/-! Logarithmic tangent vectors at the generic point of a torus subvariety. -/

namespace Q474.Geometry

variable {K F κ : Type*} [Field K] [Field F] [Algebra K F]

private theorem product_eigen (D : Derivation K F F) (f a : κ → F)
    (h : ∀ j, D (f j) = a j * f j) (s : Finset κ) :
    D (∏ j ∈ s, f j) = (∑ j ∈ s, a j) * (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, D.leibniz,
        smul_eq_mul, smul_eq_mul, h, ih]
    ring

variable [Fintype κ]

/-- The logarithmic components of a derivation pair with Laurent exponents. -/
theorem character_derivative (D : Derivation K F F) (x a : κ → F)
    (hx : ∀ i, x i ≠ 0) (coord : ∀ i, D (x i) = a i * x i) (u : κ → ℤ) :
    D (∏ j, x j ^ u j) = (∑ j, a j * (u j : F)) * (∏ j, x j ^ u j) := by
  refine product_eigen D (fun j => x j ^ u j) (fun j => a j * (u j : F)) ?_ _
  intro j
  rw [D.leibniz_zpow, coord, smul_eq_mul, zsmul_eq_mul]
  calc
    _ = a j * (u j : F) * (x j ^ (u j - 1) * x j) := by ring
    _ = _ := by rw [← zpow_add_one₀ (hx j), sub_add_cancel]

/-- The linear space of all Laurent equations vanishing at x over K. -/
noncomputable def genericEquations (K : Type*) [Field K] [Algebra K F] (x : κ → F) :
    Submodule K ((κ → ℤ) →₀ K) :=
  LinearMap.ker (Finsupp.linearCombination K (fun u : κ → ℤ => ∏ j, x j ^ u j))

theorem genericEquations_euler (x : κ → F) (hx : ∀ i, x i ≠ 0)
    (D : Derivation K F F) (v : κ → ℤ) (coord : ∀ i, D (x i) = (v i : F) * x i)
    (p : (κ → ℤ) →₀ K) (hp : p ∈ genericEquations K x) :
    diagonalOperator (fun u => ((∑ j, v j * u j : ℤ) : K)) p ∈ genericEquations K x := by
  let ev := Finsupp.linearCombination K (fun u : κ → ℤ => ∏ j, x j ^ u j)
  have vanish : ev p = 0 := hp
  rw [genericEquations, LinearMap.mem_ker]
  change ev _ = 0
  have hd : D (ev p) = 0 := by rw [vanish, D.map_zero]
  refine Eq.trans ?_ hd
  rw [diagonalOperator_expansion, map_sum]
  have expand : ev p = ∑ u ∈ p.support, p u • (∏ j, x j ^ u j) := rfl
  rw [expand, map_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [map_smul, D.map_smul, character_derivative D x (fun i => (v i : F)) hx coord]
  unfold ev
  rw [Finsupp.linearCombination_single, smul_comm, Int.cast_smul_eq_zsmul,
      zsmul_eq_mul, Int.cast_sum]
  simp only [Int.cast_mul]

/-- The generic logarithmic tangent space of a Laurent zero locus with
finite translation stabilizer contains no nonzero integral vector. -/
theorem no_integral_log_tangent [CharZero K] (x : κ → F) (hx : ∀ i, x i ≠ 0)
    (hfin : (torusStabilizer (genericEquations K x)).Finite)
    (v : κ → ℤ) (D : Derivation K F F)
    (coord : ∀ i, D (x i) = (v i : F) * x i) : v = 0 :=
  finiteStabilizer_no_euler (genericEquations K x) hfin v
    (genericEquations_euler x hx D v coord)

end Q474.Geometry
