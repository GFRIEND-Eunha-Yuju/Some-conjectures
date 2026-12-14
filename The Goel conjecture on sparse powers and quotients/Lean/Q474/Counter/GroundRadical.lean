import Q474.Counter.GroundPlaces
import Q474.Counter.ContactCount
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Field isomorphisms preserve the absolute residue degree and the global
normalization. Thus the truncated radical is unchanged on descent. -/

open IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ}

theorem primeWeight_equiv (e : K ≃+* L) (v : FinPlace K) :
    primeWeight (HeightOneSpectrum.equivOfRingEquiv
      (NumberField.RingOfIntegers.mapRingEquiv e) v) = primeWeight v := by
  let u := NumberField.RingOfIntegers.mapRingEquiv e
  let w := HeightOneSpectrum.equivOfRingEquiv u v
  have hw : w.asIdeal = v.asIdeal.map (u : 𝓞 K →+* 𝓞 L) := Ideal.comap_symm u
  have hnorm : v.asIdeal.absNorm = w.asIdeal.absNorm :=
    Nat.card_congr (Ideal.quotientEquiv v.asIdeal w.asIdeal u hw).toEquiv
  let f : K ≃ₗ[ℚ] L := { e.toAddEquiv with
    map_smul' := fun q x => by simp [Algebra.smul_def] }
  change primeWeight w = _
  unfold primeWeight
  rw [hnorm, f.finrank_eq]

theorem radical_transport (u : FinPlace K ≃ FinPlace L) (e : K →+* L)
    (hw : ∀ v, primeWeight (u v) = primeWeight v)
    (hv : ∀ v x, (u v).valuation L (e x) = v.valuation K x)
    (S : Finset (FinPlace K)) (z : Fin n → K) :
    radical (S.image u) (fun i => e (z i)) = radical S z := by
  have ho (v : FinPlace K) (x : K) :
      (placeOrder (u v) L).ord (e x) = (placeOrder v K).ord x :=
    congrArg (fun t => -WithZero.log t) (hv v x)
  unfold radical
  rw [Finset.sum_image u.injective.injOn]
  simp only [hw,ho]

theorem radicalPlaces_transport (u : FinPlace K ≃ FinPlace L) (e : K →+* L)
    (hv : ∀ v x, (u v).valuation L (e x) = v.valuation K x)
    (S : Finset (FinPlace K)) (m : ℕ) (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (he : ∀ i, e (z i) ≠ 0) :
    radicalPlaces (S.image u) m (fun i => e (z i)) he =
      (radicalPlaces S m z hz).image u := by
  ext w
  obtain ⟨v,rfl⟩ := u.surjective w
  have hm : (u v).valuation L (m : L) = v.valuation K (m : K) := by
    simpa only [map_natCast] using hv v (m : K)
  have hs (A : Finset (FinPlace K)) : u v ∈ A.image u ↔ v ∈ A := by
    constructor
    · intro h
      obtain ⟨v',hv',heq⟩ := Finset.mem_image.mp h
      exact u.injective heq ▸ hv'
    · exact Finset.mem_image_of_mem _
  rw [hs, mem_radicalPlaces, mem_radicalPlaces, hs, hm, ← map_prod, hv]

local instance groundNumberRadical : NumberField (ground K) := NumberField.of_module_finite K _

theorem ground_primeWeight (v : FinPlace K) :
    primeWeight (groundPlaceEquiv K v) = primeWeight v :=
  primeWeight_equiv (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.toRingEquiv v

theorem ground_weight (S : Finset (FinPlace K)) :
    (∑ v ∈ S.image (groundPlaceEquiv K), primeWeight v) = ∑ v ∈ S, primeWeight v := by
  rw [Finset.sum_image (groundPlaceEquiv K).injective.injOn]
  simp only [ground_primeWeight]

theorem ground_radical (S : Finset (FinPlace K)) (m : ℕ) (z : Fin n → K)
    (hz : ∀ i, z i ≠ 0) (he : ∀ i, algebraMap K (ground K) (z i) ≠ 0) :
    radical (radicalPlaces (S.image (groundPlaceEquiv K)) m
        (fun i => algebraMap K (ground K) (z i)) he)
      (fun i => algebraMap K (ground K) (z i)) = radical (radicalPlaces S m z hz) z := by
  rw [radicalPlaces_transport (groundPlaceEquiv K) (algebraMap K (ground K))
    ground_valuation S m z hz he]
  exact radical_transport (groundPlaceEquiv K) (algebraMap K (ground K))
    ground_primeWeight ground_valuation _ _

end Q474.Counter
