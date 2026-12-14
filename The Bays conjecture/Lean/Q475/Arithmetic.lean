import Q475.LaurentLinear
import Q475.SlowBridge
import Q475.Faith
import Q475.Descent
import Q475.DescentIndependent

namespace Q475

/-- Every coordinate occurs among the Laurent characters. -/
theorem coordinate_mem_character_range {n : ℕ} {F : Type*} [Field F]
    (y : Fin n → F) (i : Fin n) :
    y i ∈ Set.range (fun v : Fin n → ℤ => ∏ j, y j ^ v j) := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  change (∏ j, y j ^ (if j = i then (1 : ℤ) else 0)) = y i
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- Given full torus projection, the geometric argument supplies algebraicity
of all exponent coordinates. Laurent's two estimates and descent rule out
the resulting integer matrices in positive dimension. -/
theorem arithmetic_contradiction (HL : LaurentLog) (HC : LaurentConstant)
    {ι : Type} {n r : ℕ} (hn : 0 < n) (U : Ultrafilter ι)
    (y : Fin n → Ultra U) (hy : ∀ i, y i ≠ 0)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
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
  have hlin := laurent_linear HC U χ m α hα ζ hformula hfree h0 hne
  have hind := algebraicIndependent_of_character_linear y hlin
  have hdiv := faith_diverges U m χ ζ α hformula hfree
  have hfaith := faith_algebraic U m χ ζ α hformula hfree
  have hslow := slow_bridge HL U m α hα hi ζ χ hdiv hformula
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

end Q475
