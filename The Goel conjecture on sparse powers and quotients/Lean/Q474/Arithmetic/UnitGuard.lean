import Q474.Arithmetic.TorusPrimeCut

namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField
noncomputable section

def UnitGuard {K : Type} [Field K] [NumberField K] (xs : List K) (H : ℕ) : Prop :=
  0 < H ∧ ∀ v : FinPlace K, ¬ v.resPrime.val ∣ H → ∀ x ∈ xs, x ≠ 0 →
    (Counter.placeOrder v K).ord x = 0

theorem unitGuard_of_cover {K : Type} [Field K] [NumberField K] {a : K}
    (ha : IsIntegral ℤ a) (xs : List K) {qs : List (List Rational.Code)}
    (hc : CoversValues a (xs ++ xs.map (fun x => x⁻¹)) qs) :
    UnitGuard xs (Rational.bundleDen qs) := by
  have hH := Rational.bundleDen_pos qs
  refine ⟨hH,fun v hv x hx hn => ?_⟩
  have hu : v.valuation K (Rational.bundleDen qs : K) = 1 := by
    by_contra he
    exact hv (((Counter.mem_indexPlaces_iff_dvd ∅ _ hH v).mp
      ((Counter.mem_indexPlaces _ _ _ _).mpr ⟨he,Finset.notMem_empty _⟩)).1)
  have h := Counter.unit_of_denominator hn _ (cover_integral ha hc x (List.mem_append_left _ hx))
    (cover_integral ha hc _ (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩))) v hu
  have heq : v.abv x = 1 ↔ v.valuation K x = 1 := by
    simpa using v.abv_eq_step_zpow_iff x 0
  simp [Counter.placeOrder,heq.mp h]

theorem effective_unit_guard :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (xs : List K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel),
      FIND H : ℕ, UnitGuard xs H) := by
  eff_intro' K a rel xs hgen ha hr
  eff_obtain qs hqs := effective_value_cover K a rel (xs ++ xs.map (fun x => x⁻¹)) hgen hr
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use Rational.bundleDen qs
  · eff_apply effective_bundleDen qs
    eff
  exact unitGuard_of_cover ha xs hqs

end
end Q474.Arithmetic
