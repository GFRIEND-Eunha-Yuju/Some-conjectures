import Q474.Geometry.GaussChart
import Q474.Geometry.Norm

/-! Reduction of logarithmic Gauss equations to one variable. -/

namespace Q474.Geometry

variable {K L E F κ ι : Type*} [Field K] [Field L] [Field E] [Field F]
  [Algebra K L] [Algebra K F] [Algebra L E] [Algebra L F] [Algebra E F]
  [IsScalarTower K L F] [IsScalarTower L E F] [FiniteDimensional E F]
  [Fintype ι]

theorem gauss_norm_equations (x : κ → F) (hx : ∀ i, x i ≠ 0)
    (j : ι → κ) (a : ι → κ → L)
    (spanRows : ∀ T : Derivation K F F, ∀ i, T (x i) / x i =
      ∑ l, algebraMap L F (a l i) * (T (x (j l)) / x (j l)))
    (d : Derivation L E E) (D : Derivation L F F)
    (compat : ∀ z, D (algebraMap E F z) = algebraMap E F (d z))
    (i₀ : κ) (t : E) (ht : x i₀ = algebraMap E F t) :
    ∃ y : κ → E, (∀ i, y i ≠ 0) ∧ y i₀ = t ^ Module.finrank E F ∧
      ∀ i, d (y i) / y i =
        ∑ l, algebraMap L E (a l i) * (d (y (j l)) / y (j l)) := by
  refine ⟨fun i => Algebra.norm E (x i), fun i => Algebra.norm_ne_zero_iff.mpr (hx i),
    ?_, ?_⟩
  · change Algebra.norm E (x i₀) = _
    rw [ht, Algebra.norm_algebraMap]
  · refine logDeriv_norm_relation d D compat x hx j
      (fun l i => algebraMap L E (a l i)) ?_
    intro i
    simp only [← IsScalarTower.algebraMap_apply L E F]
    exact spanRows (D.restrictScalars K) i

omit [Algebra K L] [IsScalarTower K L F] in
theorem gauss_residue_vanishes [CharZero K] [Fintype κ]
    (x : κ → F) (hx : ∀ i, x i ≠ 0)
    (hfin : NoEulerDirection (genericEquations K x))
    (B : ι → Derivation K F F) (a : ι → κ → L)
    (rows : ∀ l i, B l (x i) / x i = algebraMap L F (a l i))
    (j : ι → κ) (v : κ → ℤ)
    (relation : ∀ i, (v i : L) = ∑ l, a l i * (v (j l) : L)) :
    v = 0 := by
  refine gauss_chart_no_integral_relation x hx hfin B
    (fun l i => algebraMap L F (a l i)) rows j v ?_
  intro i
  simpa only [map_intCast, map_sum, map_mul] using congrArg (algebraMap L F) (relation i)

end Q474.Geometry
