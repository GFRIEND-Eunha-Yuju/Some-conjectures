import Q475.Dagger
import Q475.AlgebraicBridge

namespace Q475

theorem AlgebraicSupport.arithmetic (H : AlgebraicSupport)
    {ι : Type} {n r : ℕ} (hn : 0 < n) (U : Ultrafilter ι)
    (y : Fin n → Ultra U) (hy : ∀ i, y i ≠ 0)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (ha : ∀ t, IsAlgebraic ℚ (α t))
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0)
    (ζ : (Fin n → ℤ) → ℂ)
    (hformula : ∀ v : Fin n → ℤ, (∏ i, y i ^ v i) =
      germHom U (fun a => ζ v * ∏ t, α t ^ (m a v t)))
    (hfree : ∀ v : Fin n → ℤ, v ≠ 0 → ∀ c : ℂ,
      (∏ i, y i ^ v i) ≠ algebraMap ℂ (Ultra U) c)
    (halg : AlgebraicIndependent ℂ y → ∀ v j,
      IsAlgebraic (IntermediateField.adjoin ℂ (Set.range y))
        (germHom U (fun a => (m a v j : ℂ)))) : False := by
  classical
  let χ := fun v : Fin n → ℤ => ∏ i, y i ^ v i
  have h0 : χ 0 = 1 := by simp [χ]
  have hne (v) : χ v ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hy i)
  have hadd (u v) : χ (u + v) = χ u * χ v := by
    simp only [χ, Pi.add_apply, zpow_add₀ (hy _), Finset.prod_mul_distrib]
  have hdiv := faith_diverges U m χ ζ α hformula hfree
  have hlin := H.linear U χ m α hα ha hi ζ hdiv hformula h0 hne
  have hind := algebraicIndependent_of_character_linear y hlin
  have hfaith := faith_algebraic U m χ ζ α hformula hfree
  have hslow := H.slow U m α hα ha hi ζ χ hdiv hformula
  have hvar : ∃ v : Fin n → ℤ, v ≠ 0 :=
    ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (⟨0, hn⟩ : Fin n) : (1 : ℤ) = 0)⟩
  refine descent_false χ (fun v j => germHom U (fun a => (m a v j : ℂ)))
    h0 hadd hlin hvar hfaith hslow ?_
  have hle : IntermediateField.adjoin ℂ (Set.range y) ≤
      IntermediateField.adjoin ℂ (Set.range χ) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℂ (Set.range χ)
      (coordinate_mem_character_range y i)
  intro v j
  exact IsAlgebraic.tower_top_of_subalgebra_le
    (A := (IntermediateField.adjoin ℂ (Set.range y)).toSubalgebra)
    (B := (IntermediateField.adjoin ℂ (Set.range χ)).toSubalgebra)
    hle (halg hind v j)

/-- The algebraic-base version suffices in every positive dimension,
since each chosen exponential generator is an N-th root of an algebraic number. -/
theorem AlgebraicSupport.dagger (H : AlgebraicSupport)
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
  refine H.arithmetic hn U (expColumn V Λ U) hy (fun a => rowMap (M a))
    α hα (fun j => generator_exp_div_algebraic (β j) N hN (ha j)) hi (fun v => ∏ i, ζ i ^ v i) (generator_character U x M α ζ hα hz ht)
    (generic_free V Λ U hfree hU) ?_
  intro hai
  apply generator_row_algebraic U M (IntermediateField.adjoin ℂ (Set.range (expColumn V Λ U)))
  refine matrix_algebraic U x β M k N (fun a i => halg a.val a.property.1 i)
    (baker_checked _ _ hli ?_) hM (dim_to_algebraic V Λ U hd hai)
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero, Complex.exp_two_pi_mul_I]
    exact isAlgebraic_one
  · simp only [Fin.cons_succ]
    exact ha i

end Q475
