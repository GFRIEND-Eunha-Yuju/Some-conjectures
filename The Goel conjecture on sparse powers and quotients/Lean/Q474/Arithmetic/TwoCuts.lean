import Q474.Arithmetic.TorusQuotientCut

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField
noncomputable section

set_option maxHeartbeats 2400000 in
theorem effective_two_cuts (hcut : EffectiveTorusPrime) (hnz : EffectiveTorusNonzero)
    (extra : Prop) (he : extra → EffectiveTorusExpansion) :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : ι → K) (b : K)
        (x y : AddMonoidAlgebra K (Option ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (hg : ∀ i, g i ≠ 0)
        (_ : ∀ c : ι → ℤ, c ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ c i) ^ m))
        (z : 𝓞 K) (_ : b = (z : K)) (_ : z ≠ 0),
      FIND t : ℕ × ℕ, (y ≠ 0 → TorusDivisionCut g hg z x y t.1) ∧
        (extra → y ≠ 0 → TorusQuotientCut g hg x y t.2)) := by
  have hd := effective_torus_division_cut hcut hnz
  by_cases h : extra
  · have hq' := effective_torus_quotient_cut (he h)
    eff_intro' ι K a rel g b x y hgen ha hr hg hind z hb hz
    eff_cases hy : y = 0
    · eff
    · eff_use (0,0)
      · eff
      exact ⟨fun h => (h hy).elim,fun _ h => (h hy).elim⟩
    eff_obtain A hA := hd ι K a rel g b x y hgen ha hr hg hind z hb hz hy
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_obtain B hB := hq' ι K a rel g x y hgen ha hr hg hind hy
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_use (A,B)
    · eff
    exact ⟨fun _ => hA,fun _ _ => hB⟩
  · eff_intro' ι K a rel g b x y hgen ha hr hg hind z hb hz
    eff_cases hy : y = 0
    · eff
    · eff_use (0,0)
      · eff
      exact ⟨fun h => (h hy).elim,fun _ h => (h hy).elim⟩
    eff_obtain A hA := hd ι K a rel g b x y hgen ha hr hg hind z hb hz hy
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_use (A,0)
    · eff
    exact ⟨fun _ => hA,fun h' => (h h').elim⟩

end
end Q474.Arithmetic

