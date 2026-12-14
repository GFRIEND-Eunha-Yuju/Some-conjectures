import Q475.Dimension
import Q475.Generator
import Q475.GeneratorChar
import Q475.BakerMatrix
import Q475.Arithmetic

namespace Q475

/-- Baker's homogeneous linear independence theorem for logarithms. -/
def BakerLog : Prop := ∀ (r : ℕ) (β : Fin r → ℂ), LinearIndependent ℚ β →
    (∀ j, IsAlgebraic ℚ (Complex.exp (β j))) → LinearIndependent (algebraicClosure ℚ ℂ) β

theorem bays_dagger (HB : BakerLog) (HL : LaurentLog) (HC : LaurentConstant)
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (hir : Irred V)
    (hfree : MultFree V) (hd : DimLE V n) (Λ : AddSubgroup (Fin n → ℂ))
    (hfg : Λ.FG) (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) :
    ¬ DenseGraph V Λ := by
  classical
  intro h
  obtain ⟨U,hU⟩ := generic_filter V Λ hir h
  let x : Hits V Λ → Fin n → ℂ := fun a => a.val
  obtain ⟨r, β, hli, ha, N, hN, hrep⟩ := generator_representation Λ hfg halg
  choose M k hM using fun a : Hits V Λ => hrep a.val a.property.1
  obtain ⟨ζ,hζ,ht⟩ := generator_untwist U β N hN x M k hM
  let α := fun j => Complex.exp (β j / (N : ℂ))
  have hα : ∀ j, α j ≠ 0 := fun j => Complex.exp_ne_zero _
  have hz : ∀ i, ζ i ≠ 0 := by
    intro i hi
    simpa [hi,hN.ne'] using hζ i
  have hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0 :=
    fun z he => generator_exp_div_independent β hli N hN z 1 Nat.one_pos (by rw [pow_one]; exact he)
  have hy : ∀ i, expColumn V Λ U i ≠ 0 := fun i =>
    (germHom_ne_zero U _).mpr (Filter.Eventually.of_forall fun a => Complex.exp_ne_zero _)
  refine arithmetic_contradiction HL HC hn U (expColumn V Λ U) hy (fun a => rowMap (M a))
    α hα hi (fun v => ∏ i, ζ i ^ v i) (generator_character U x M α ζ hα hz ht)
    (generic_free V Λ U hfree hU) ?_
  intro hai
  apply generator_row_algebraic U M (IntermediateField.adjoin ℂ (Set.range (expColumn V Λ U)))
  refine matrix_algebraic U x β M k N (fun a i => halg a.val a.property.1 i)
    (HB _ _ hli ?_) hM (dim_to_algebraic V Λ U hd hai)
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero, Complex.exp_two_pi_mul_I]
    exact isAlgebraic_one
  · simp only [Fin.cons_succ]
    exact ha i

end Q475
