import Q474.Geometry.GaussNorm
import Q474.Geometry.Residue
import Q474.Geometry.ExtendDerivation

/-! A nonconstant coordinate in a generic Gauss fibre leads to a nonzero
integral logarithmic tangent vector via norm followed by residue. -/

namespace Q474.Geometry

variable {K L F κ ι : Type*} [Field K] [Field L] [Field F]
  [CharZero K] [CharZero L] [CharZero F]
  [Algebra K L] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
  [Fintype ι] [Fintype κ]

set_option maxHeartbeats 1200000 in
theorem gauss_parameter_impossible
    (x : κ → F) (hx : ∀ i, x i ≠ 0)
    (hfin : NoEulerDirection (genericEquations K x))
    (B : ι → Derivation K F F) (a : ι → κ → L)
    (rows : ∀ l i, B l (x i) / x i = algebraMap L F (a l i))
    (j : ι → κ)
    (spanRows : ∀ T : Derivation K F F, ∀ i, T (x i) / x i =
      ∑ l, algebraMap L F (a l i) * (T (x (j l)) / x (j l)))
    (i₀ : κ) (ht : Transcendental L (x i₀))
    [finite : Module.Finite (IntermediateField.adjoin L ({x i₀} : Set F)) F]
    (d : Derivation L (IntermediateField.adjoin L ({x i₀} : Set F))
      (IntermediateField.adjoin L ({x i₀} : Set F)))
    (hdt : d (IntermediateField.AdjoinSimple.gen L (x i₀)) = 1) : False := by
  let E := IntermediateField.adjoin L ({x i₀} : Set F)
  let t : E := IntermediateField.AdjoinSimple.gen L (x i₀)
  obtain ⟨D, compat⟩ := exists_extension_derivation F d
  obtain ⟨y, hy, hpow, chart⟩ :=
    gauss_norm_equations x hx j a spanRows d D compat i₀ t rfl
  have hD : D (x i₀) = 1 := by
    change D (algebraMap E F t) = 1
    rw [compat, show d t = 1 from hdt, map_one]
  have hrel (i : κ) :
      D (algebraMap E F (y i)) / algebraMap E F (y i) =
        ∑ l, algebraMap L F (a l i) *
          (D (algebraMap E F (y (j l))) / algebraMap E F (y (j l))) := by
    simpa only [E, map_div₀, map_sum, map_mul, compat,
      ← IsScalarTower.algebraMap_apply L (IntermediateField.adjoin L ({x i₀} : Set F)) F]
      using congrArg (algebraMap E F) (chart i)
  have hp : algebraMap E F (y i₀) = x i₀ ^ Module.finrank E F := by
    rw [hpow, map_pow]
    rfl
  obtain ⟨v, hv, hr⟩ := gauss_chart_integral_residue D ht hD
    (fun i => algebraMap E F (y i))
    (fun i => (map_ne_zero_iff (algebraMap E F) (algebraMap E F).injective).mpr (hy i))
    (fun i => (y i).property) i₀ (Module.finrank E F) hp a j hrel
  have hz := gauss_residue_vanishes x hx hfin B a rows j v hr
  have hn : Module.finrank E F ≠ 0 := Module.finrank_pos.ne'
  rw [hz, Pi.zero_apply] at hv
  exact hn (Int.ofNat_inj.mp hv.symm)

end Q474.Geometry
