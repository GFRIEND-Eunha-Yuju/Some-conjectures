import Q474.Geometry.GenericTangent

/-! Linear combinations of rows in a logarithmic Gauss chart. -/

namespace Q474.Geometry

variable {K F κ ι : Type*} [Field K] [Field F] [Algebra K F] [Fintype ι]

/-- No nontrivial integral one-parameter direction acts infinitesimally
on the Laurent equations. This can be checked on the equations themselves
even if the base field has few rational points. -/
def NoEulerDirection [Fintype κ] (I : Submodule K ((κ → ℤ) →₀ K)) : Prop :=
  ∀ v : κ → ℤ, (∀ p ∈ I,
    diagonalOperator (fun u => ((∑ j, v j * u j : ℤ) : K)) p ∈ I) → v = 0

theorem noEulerDirection_of_finite [CharZero K] [Fintype κ]
    (I : Submodule K ((κ → ℤ) →₀ K)) (hfin : (torusStabilizer I).Finite) :
    NoEulerDirection I := finiteStabilizer_no_euler I hfin

theorem combine_log_rows (x : κ → F) (hx : ∀ i, x i ≠ 0)
    (D : ι → Derivation K F F) (a : ι → κ → F)
    (rows : ∀ l i, D l (x i) / x i = a l i) (b : ι → F) :
    ∃ T : Derivation K F F, ∀ i, T (x i) = (∑ l, a l i * b l) * x i := by
  let g : F →ₗ[K] F := ∑ l, b l • (D l).toLinearMap
  have hg (z : F) : g z = ∑ l, b l * D l z := by
    unfold g
    rw [LinearMap.sum_apply]
    rfl
  have hp : ∀ y z, g (y*z) = y • g z + z • g y := by
    intro y z
    simp only [hg, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [(D l).leibniz, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨Derivation.mk' g hp, fun i => ?_⟩
  change g (x i) = _
  rw [hg, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [(div_eq_iff (hx i)).mp (rows l i)]
  ring

/-- In a chart with pivot columns j, the coefficients of a tangent
vector are its values in the pivot columns. -/
theorem gauss_chart_no_integral_relation [Fintype κ] [CharZero K]
    (x : κ → F) (hx : ∀ i, x i ≠ 0)
    (hfin : NoEulerDirection (genericEquations K x))
    (D : ι → Derivation K F F) (a : ι → κ → F)
    (rows : ∀ l i, D l (x i) / x i = a l i)
    (j : ι → κ) (v : κ → ℤ)
    (relation : ∀ i, (v i : F) = ∑ l, a l i * (v (j l) : F)) :
    v = 0 := by
  obtain ⟨T, hT⟩ := combine_log_rows x hx D a rows (fun l => (v (j l) : F))
  exact hfin v (genericEquations_euler x hx T v (fun i => by rw [hT, ← relation]))

end Q474.Geometry
