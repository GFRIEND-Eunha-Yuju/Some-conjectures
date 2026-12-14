import Q473.HeightBridge.Arithmetic

/-! Northcott finiteness for the normalized affine height of the place data. -/

namespace Q473.Height

variable (k : Type) [Field k] [NumberField k] (data : FieldPlaces k)

/-- Reindex the two homogeneous coordinates and use the local sum formula. -/
theorem scalar_logHeight₁_eq
    (localSum : ∀ x : Option Unit → k, (Set.range x).Finite →
      _root_.Height.logHeight x / Module.finrank ℚ k =
        ∑ᶠ v, data.weight v * Real.log (⨆ i, data.abv v (x i)))
    (z : k) :
    _root_.Height.logHeight₁ z / Module.finrank ℚ k =
      ∑ᶠ v, data.weight v * Real.log (max 1 (data.abv v z)) := by
  let e : Option Unit ≃ Fin 2 :=
    { toFun := fun i => Option.elim i 1 (fun _ => 0)
      invFun := ![some (), none]
      left_inv := by rintro (_ | ⟨⟩) <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  rw [_root_.Height.logHeight₁_eq_logHeight,
    ← _root_.Height.logHeight_comp_equiv e ![z, 1], localSum _ (Set.finite_range _)]
  refine finsum_congr fun v => ?_
  apply congrArg (fun r => data.weight v * Real.log r)
  let f : Option Unit → ℝ := fun i => data.abv v (![z, 1] (e i))
  change (⨆ i, f i) = max 1 (data.abv v z)
  have hone : f none = 1 := map_one (data.abv v)
  apply le_antisymm
  · apply ciSup_le
    rintro (_ | ⟨⟩)
    · exact hone.le.trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le (hone.ge.trans (le_ciSup (Set.finite_range f).bddAbove none))
      (le_ciSup (Set.finite_range f).bddAbove (some ()))

/-- Northcott's bound for the unnormalized height is applied at degree times
the requested bound. No finiteness assumption on the place set is needed. -/
theorem scalar_northcott
    (localSum : ∀ x : Option Unit → k, (Set.range x).Finite →
      _root_.Height.logHeight x / Module.finrank ℚ k =
        ∑ᶠ v, data.weight v * Real.log (⨆ i, data.abv v (x i))) :
    ∀ r : ℝ, {z : k | (∑ᶠ u, data.weight u * Real.log (max 1 (data.abv u z))) ≤ r}.Finite := by
  intro r
  have hdeg : (0 : ℝ) < (Module.finrank ℚ k : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  refine (NumberField.finite_setOfPred_logHeight₁_le k (r * Module.finrank ℚ k)).subset ?_
  intro z hz
  change _root_.Height.logHeight₁ z ≤ r * Module.finrank ℚ k
  apply (div_le_iff₀ hdeg).mp
  rw [scalar_logHeight₁_eq k data localSum z]
  exact hz

end Q473.Height
