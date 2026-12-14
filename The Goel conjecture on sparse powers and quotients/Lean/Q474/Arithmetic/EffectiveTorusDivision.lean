import Q474.Arithmetic.TorusDivisionCut

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField
noncomputable section

set_option maxHeartbeats 5000000 in
theorem effective_torus_division_cut (hcut : EffectiveTorusPrime) (hnz : EffectiveTorusNonzero) :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : ι → K) (b : K)
        (x y : AddMonoidAlgebra K (Option ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (hg : ∀ i, g i ≠ 0)
        (_ : ∀ c : ι → ℤ, c ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ c i) ^ m))
        (z : 𝓞 K) (_ : b = (z : K)) (_ : z ≠ 0) (_ : y ≠ 0),
      FIND B : ℕ, TorusDivisionCut g hg z x y B) := by
  unfold EffectiveTorusPrime at hcut
  unfold EffectiveTorusNonzero at hnz
  eff_intro' ι K a rel g b x y hgen ha hr hg hind z hb hz hy
  eff_cases hx : x = 0
  · eff
  · eff_obtain B hB := hnz ι K a rel g y hgen ha hr hg hind hy
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_use B
    · eff
    exact fun m hm => ⟨hB m hm,fun _ => ⟨1,one_ne_zero,by rw [hx,mul_zero]; exact dvd_zero _⟩⟩
  eff_obtain q hq := effective_laurent_rows (Option ι) K a rel x y hgen ha hr hx hy
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  obtain ⟨hu,hv,hp,hdis,_,he,hf⟩ := hq
  eff_obtain H hH := effective_quotient_guard ι K a rel g b q.2.1 q.2.2.2.1 hgen ha hr
    hg z hb hz hu hv
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  let p := fun i => laurentMap K (Option ι) (rowEntry q.1 i).1
  eff_have : getE (laurentMap K (Option ι))
  · eff_apply effective_laurentMap (Option ι) K <;> eff
  eff_have : getE p
  · unfold p rowEntry
    eff
  eff_obtain B hB := hcut ι K a rel g q.1.length p H hgen ha hr hg hind hp hdis hH.1
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  have hprod : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne_zero
  eff_obtain N hN := hnz ι K a rel g (∏ i, p i) hgen ha hr hg hind hprod
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use max B N
  · eff
  exact divisionCut_of_torus g hg z x y _ _ hu hv p hp _ _ he hf H B N hH hB hN

end
end Q474.Arithmetic
