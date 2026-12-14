import Q474.RationalPoint
import Q474.Counter.IndexWeight

/-! Transfer an isolated prime from the bottom intermediate field of the
algebraic closure to K. Prime powers, not just the underlying prime ideals,
are transported by the ring-of-integers isomorphism. -/

open IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter

theorem intValuation_equiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] (e : R ≃+* S)
    (v : HeightOneSpectrum R) (a : R) :
    (HeightOneSpectrum.equivOfRingEquiv e v).intValuation (e a) = v.intValuation a := by
  by_cases ha : a = 0
  · simp [ha]
  let w := HeightOneSpectrum.equivOfRingEquiv e v
  have hw : w.asIdeal = v.asIdeal.map e := Ideal.comap_symm e
  have hp (n : ℕ) :
      w.intValuation (e a) ≤ WithZero.exp (-(n : ℤ)) ↔
        v.intValuation a ≤ WithZero.exp (-(n : ℤ)) := by
    rw [w.intValuation_le_pow_iff_mem, v.intValuation_le_pow_iff_mem,
      hw, ← Ideal.map_pow, Ideal.apply_mem_of_equiv_iff]
  change w.intValuation (e a) = _
  refine le_antisymm ?_ ?_
  · rw [v.intValuation_eq_exp_neg_multiplicity ha, hp]
    exact (v.intValuation_eq_exp_neg_multiplicity ha).le
  · have he : e a ≠ 0 := (map_ne_zero_iff _ e.injective).mpr ha
    rw [w.intValuation_eq_exp_neg_multiplicity he, ← hp]
    exact (w.intValuation_eq_exp_neg_multiplicity he).le

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem valuation_equiv (e : K ≃+* L) (v : FinPlace K) (x : K) :
    (HeightOneSpectrum.equivOfRingEquiv (NumberField.RingOfIntegers.mapRingEquiv e) v).valuation
      L (e x) = v.valuation K x := by
  let u := NumberField.RingOfIntegers.mapRingEquiv e
  let w := HeightOneSpectrum.equivOfRingEquiv u v
  have h (a : 𝓞 K) : w.valuation L (e (algebraMap (𝓞 K) K a)) =
      v.valuation K (algebraMap (𝓞 K) K a) := by
    change w.valuation L (algebraMap (𝓞 L) L (u a)) = _
    rw [w.valuation_of_algebraMap, v.valuation_of_algebraMap]
    exact intValuation_equiv u v a
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  change w.valuation L (e _) = _
  rw [map_div₀, map_div₀, map_div₀, h a, h b]

local instance groundNumberPlaces : NumberField (ground K) := NumberField.of_module_finite K _

noncomputable def groundPlaceEquiv (K : Type) [Field K] [NumberField K] :
    FinPlace K ≃ FinPlace (ground K) :=
  HeightOneSpectrum.equivOfRingEquiv (NumberField.RingOfIntegers.mapRingEquiv
    (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.toRingEquiv)

theorem ground_valuation (v : FinPlace K) (x : K) :
    (groundPlaceEquiv K v).valuation (ground K) (algebraMap K (ground K) x) =
      v.valuation K x := by
  let e := (IntermediateField.botEquiv K (AlgebraicClosure K)).symm
  have hx : e x = algebraMap K (ground K) x := by
    simpa only [Algebra.algebraMap_self_apply] using e.commutes x
  rw [← hx]
  exact valuation_equiv e.toRingEquiv v x

theorem ground_places (S : Finset (FinPlace K)) :
    ∃ T : Finset (FinPlace (ground K)), ∀ v : FinPlace (ground K), v ∉ T →
      ∃ w : FinPlace K, w ∉ S ∧ ∀ x : K,
        (placeOrder v (ground K)).ord (algebraMap K (ground K) x) = (placeOrder w K).ord x := by
  refine ⟨S.image (groundPlaceEquiv K), ?_⟩
  intro v hv
  obtain ⟨w,rfl⟩ := (groundPlaceEquiv K).surjective v
  refine ⟨w,fun hw => hv (Finset.mem_image_of_mem _ hw),fun x => ?_⟩
  exact congrArg (fun t => -WithZero.log t) (ground_valuation w x)

theorem ground_isolation {ι : Type} (S : Finset (FinPlace K)) :
    ∃ T : Finset (FinPlace (ground K)), ∀ (m : ℕ) (z : ι → K) (i : ι),
      (∃ v : FinPlace (ground K), v ∉ T ∧ v.valuation (ground K) (m : ground K) = 1 ∧
        (placeOrder v (ground K)).ord (algebraMap K (ground K) (z i)) = 1 ∧
        ∀ j, j ≠ i → (placeOrder v (ground K)).ord (algebraMap K (ground K) (z j)) = 0) →
      ∃ w : FinPlace K, w ∉ S ∧ w.valuation K (m : K) = 1 ∧
        (placeOrder w K).ord (z i) = 1 ∧ ∀ j, j ≠ i → (placeOrder w K).ord (z j) = 0 := by
  refine ⟨S.image (groundPlaceEquiv K), ?_⟩
  rintro m z i ⟨v,hv,hm,hi,hj⟩
  obtain ⟨w,rfl⟩ := (groundPlaceEquiv K).surjective v
  have he (x : K) :
      (placeOrder (groundPlaceEquiv K w) (ground K)).ord (algebraMap K (ground K) x) =
        (placeOrder w K).ord x := congrArg (fun t => -WithZero.log t) (ground_valuation w x)
  refine ⟨w,fun hw => hv (Finset.mem_image_of_mem _ hw),?_,?_,?_⟩
  · rw [← ground_valuation w, map_natCast]
    exact hm
  · rwa [← he]
  · intro j hji
    rw [← he]
    exact hj j hji

end Q474.Counter
