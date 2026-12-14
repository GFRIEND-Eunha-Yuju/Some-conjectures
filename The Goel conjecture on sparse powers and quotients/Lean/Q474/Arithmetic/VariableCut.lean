import Q474.Arithmetic.PowerCut
import Q474.Arithmetic.UnitPresentation

import Q474.Counter.OrbitFactor

namespace Q474.Arithmetic
open Q474.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped NumberField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {n : ℕ}
local notation "Λ" => Multiplicative (ι → ℤ)
local notation "A" => AddMonoidAlgebra K (ι → ℤ)

set_option maxHeartbeats 1800000 in
theorem variableCut_of_torus (g : ι → K) (hg : ∀ i, g i ≠ 0)
    (χ : Λ →* Kˣ) (hχ : ∀ b, (χ b : K) = ∏ j, g j ^ b.toAdd j)
    (p : Fin n → A) (hp : ∀ i, Prime (p i))
    (w : ℕ) (c u : K) (hc : c ≠ 0) (hu : u ≠ 0)
    (b : ι → ℤ) (hb : (χ (Multiplicative.ofAdd b) : K) = u ^ w)
    (x : A) (e : Fin n → ℕ)
    (hx : x = AddMonoidAlgebra.single b c * ∏ i, p i ^ e i)
    (H B : ℕ) (hH : UnitGuard [c,u] H)
    (hB : TorusPrimeCut g hg (fun i => pureLift (p i)) H B) :
    IsUnit (AddMonoidAlgebra.single b c) →
    Squarefree x → 1 < x.coeff.support.card →
    ∀ m > B, ∃ v : FinPlace K, (Counter.placeOrder v K).ord (orbitPower χ x m) = 1 := by
  intro ha hs hcard
  have hn : ¬ IsUnit x := by
    intro h
    obtain ⟨z,hz,_,he,_⟩ := unitPresentation_exists g 1 x χ hχ
      (fun t => ⟨χ t,(pow_one _).symm⟩) h
    rw [he,AddMonoidAlgebra.coeff_single,Finsupp.support_single_ne_zero _ hz,
      Finset.card_singleton] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨k,hk⟩ := Counter.exists_exponent_one_of_squarefree ha p e (hx ▸ hs) (hx ▸ hn)
  let f := fun i => orbitPower χ (p i)
  have htail (m : ℕ) (hm : B + 1 ≤ m) (i : Fin n) :
      f i m ≠ 0 ∧ ∃ v : FinPlace K, (Counter.placeOrder v K).ord c = 0 ∧ (Counter.placeOrder v K).ord u = 0 ∧
        (Counter.placeOrder v K).ord (f i m) = 1 ∧ ∀ j, j ≠ i → (Counter.placeOrder v K).ord (f j m) = 0 := by
    have hv (j : Fin n) :
        torusEvaluation (orbitTuple g hg m) (pureLift (p j)) = f j m := by
      rw [pureLift_eq,torusEmbed_eval g hg ((Units.coeHom K).comp χ) hχ m (by omega),
        constant_eval]
      rfl
    obtain ⟨v,hv',_,h1,h0⟩ := hB m hm i (pureLift_support (hp i))
    simp only [hv] at h1
    refine ⟨?_,v,hH.2 v hv' c (by simp) hc,
      hH.2 v hv' u (by simp) hu,h1,fun j hj => ?_⟩
    · intro hz
      simp [Counter.placeOrder,hz] at h1
    · rw [← hv]
      exact h0 j hj
  have he (m) : orbitPower χ x m = pisotValue c u w f e m := by
    apply pisot_progression_of_factorization χ _ _ hb
      (fun i => AddMonoidAlgebra.toMultiplicative K (ι → ℤ) (p i)) e _ m
    rw [hx,map_mul,map_prod]
    simp
  intro m hm
  obtain ⟨v,hvc,hvu,hi,hrest⟩ := (htail m hm k).2
  let q := Counter.placeOrder v K
  change q.ord c = 0 at hvc
  change q.ord u = 0 at hvu
  have hv : q.ord (c * (u ^ w) ^ m) = 0 := by
    rw [q.mul hc (pow_ne_zero _ (pow_ne_zero _ hu)), q.at_power (pow_ne_zero _ hu),
      q.at_power hu, hvc, hvu, mul_zero, mul_zero, add_zero]
  refine ⟨v,?_⟩
  change q.ord (orbitPower χ x m) = 1
  rw [he, pisotValue, q.at_isolated (mul_ne_zero hc (pow_ne_zero _ (pow_ne_zero _ hu)))
    hv (fun j => f j m) e (fun j => (htail m hm j).1) k hi hrest, hk, Nat.cast_one]

set_option maxHeartbeats 4000000 in
theorem effective_variable_cut (hcut : EffectiveTorusPrime) :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : ι → K)
        (x : AddMonoidAlgebra K (ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (_ : ∀ i, g i ≠ 0)
        (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m))
        (χ : Multiplicative (ι → ℤ) →* Kˣ)
        (_ : ∀ b, (χ b : K) = ∏ j, g j ^ b.toAdd j) (_ : Function.Injective χ),
      FIND B : ℕ, Squarefree x → 1 < x.coeff.support.card →
        ∀ m > B, ∃ v : FinPlace K, (Counter.placeOrder v K).ord (orbitPower χ x m) = 1) := by
  unfold EffectiveTorusPrime at hcut
  eff_intro' ι K a rel g x hgen ha hr hg hind χ hχ hinj
  eff_cases hx : x = 0
  · eff
  · eff_use 0
    · eff
    intro _ hcard
    simp [hx] at hcard
  have hlift : ∀ b, ∃ u : Kˣ, χ b = u ^ 1 := fun b => ⟨χ b,(pow_one _).symm⟩
  eff_obtain z hz := effective_laurent_rows ι K a rel x 1 hgen ha hr hx one_ne_zero
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  obtain ⟨hu,_,hp,hdis,_,he,_⟩ := hz
  eff_obtain v hv := effective_unitPresentation ι K g 1 z.2.1 χ hχ hlift hu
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
  rw [hu'] at he hu
  exact variableCut_of_torus g hg χ hχ p hp 1 _ _ hc hn v.1
    ((hχ _).trans hv') x _ he H B hH hB hu

end
end Q474.Arithmetic
