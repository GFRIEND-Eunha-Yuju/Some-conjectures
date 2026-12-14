import Q474.Arithmetic.PowerCut
import Q474.Arithmetic.UnitPresentation

namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
theorem effective_orbit_power_cut (hcut : EffectiveTorusPrime) :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : ι → K) (d w : ℕ)
        (x : AddMonoidAlgebra K (ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (_ : ∀ i, g i ≠ 0)
        (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m))
        (χ : Multiplicative (ι → ℤ) →* Kˣ)
        (_ : ∀ b, (χ b : K) = ∏ j, g j ^ b.toAdd j) (_ : Function.Injective χ)
        (_ : ∀ b, ∃ u : Kˣ, χ b = u ^ w) (_ : 0 < d) (_ : d ∣ w),
      FIND B : ℕ, PowerCut (orbitPower χ x) d B) := by
  unfold EffectiveTorusPrime at hcut
  eff_intro' ι K a rel g d w x hgen ha hr hg hind χ hχ hinj hlift hd hdw
  eff_cases hx : x = 0
  · eff
  · eff_use 0
    · eff
    exact Or.inl ⟨fun _ => 0,⟨0,fun _ => (map_zero _).symm⟩,fun m => by
      simp [orbitPower,hx,zero_pow hd.ne']⟩
  eff_obtain z hz := effective_laurent_rows ι K a rel x 1 hgen ha hr hx one_ne_zero
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  obtain ⟨hu,_,hp,hdis,_,he,_⟩ := hz
  eff_obtain v hv := effective_unitPresentation ι K g w z.2.1 χ hχ hlift hu
  · eff
  · eff
  · eff
  · eff
  · eff
  obtain ⟨hc,hn,hu',hv'⟩ := hv
  eff_obtain H hH := effective_unit_guard K a rel [v.2.1,v.2.2] hgen ha hr
  · eff
  · eff
  · eff
  · eff
  · eff
  let p := fun i => laurentMap K ι (rowEntry z.1 i).1
  have hprime := pureLift_primes g hg ((Units.coeHom K).comp χ) hχ
    (fun _ _ h => hinj (Units.ext h)) p hp hdis
  eff_have : getE (laurentMap K ι)
  · eff_apply effective_laurentMap ι K <;> eff
  eff_have : getE (fun i => pureLift (p i))
  · eff_intro i
    eff_apply effective_pureLift ι K (p i)
    · eff
    unfold p rowEntry
    eff
  eff_obtain B hB := hcut ι K a rel g z.1.length (fun i => pureLift (p i)) H
    hgen ha hr hg hind hprime.1 hprime.2 hH.1
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use B
  · eff
  rw [hu'] at he
  exact powerCut_of_torus g hg χ hχ p hp d w hdw _ _ hc hn v.1
    ((hχ _).trans hv') x _ he H B hH hB

end
end Q474.Arithmetic
