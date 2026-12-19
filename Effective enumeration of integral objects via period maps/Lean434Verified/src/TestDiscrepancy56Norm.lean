import TestDiscrepancy56Etale
/-! Propagating a unit across a modification, by the constant term of a minimal polynomial. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set Polynomial
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

section Algebra
variable {A B R S K L : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
    [Field K] [Field L]

/-- A unit integral together with its inverse satisfies a polynomial with constant term one. -/
lemma unit_equation (i : R →+* S) (hi : i.IsIntegral) (t : S) (ht : IsUnit t) :
    ∃ Q : R[X], Q.eval₂ i t = 0 ∧ Q.coeff 0 = 1 := by
  obtain ⟨u, rfl⟩ := ht
  obtain ⟨P, hP, he⟩ := hi (↑(u⁻¹) : S)
  let : Invertible (↑(u⁻¹) : S) := ⟨↑u, u.mul_inv, u.inv_mul⟩
  exact ⟨P.reverse, (eval₂_reverse_eq_zero_iff i (↑(u⁻¹) : S) P).mpr he,
    (coeff_zero_reverse P).trans hP⟩

/-- The constant term vanishes at every zero of the section. -/
lemma constant_mem (i : A →+* B) (b : Ideal B) (t : B) (ht : t ∈ b)
    (P : A[X]) (he : P.eval₂ i t = 0) : i (P.coeff 0) ∈ b := by
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  have h := congrArg (Ideal.Quotient.mk b) he
  rw [hom_eval₂, (Ideal.Quotient.eq_zero_iff_mem).mpr ht, eval₂_at_zero, map_zero (Ideal.Quotient.mk b)] at h
  exact h

/-- A single polynomial on the base controls every affine chart with the same generic
field. No flatness of the finite Stein algebra and no connected-fibre theorem. -/
lemma constant_unit [IsDomain A] [IsIntegrallyClosed A] [IsDomain B]
    [Algebra A K] [IsFractionRing A K] (i : A →+* B) (hi : i.IsIntegral)
    (t : B) (j : B →+* L) (φ : K →+* L) (hij : ∀ a, j (i a) = φ (algebraMap A K a))
    (r : A →+* R) (k : R →+* K) (hk : Function.Injective k)
    (hr : ∀ a, k (r a) = algebraMap A K a)
    (q : R →+* S) (hq : q.IsIntegral) (l : S →+* L) (hl : ∀ a, l (q a) = φ (k a))
    (v : S) (hv : IsUnit v) (ht : l v = j t) :
    letI := i.toAlgebra
    IsUnit (r ((minpoly A t).coeff 0)) := by
  let := i.toAlgebra
  let := φ.toAlgebra
  let := j.toAlgebra
  let := (φ.comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a ↦ (hij a).symm)
  have hit : _root_.IsIntegral A t := hi t
  let P := minpoly A t
  obtain ⟨Q, hQ, hc⟩ := unit_equation q hq v hv
  have hdiv : (P.map r).map k ∣ Q.map k := by
    rw [Polynomial.map_map, show k.comp r = algebraMap A K from RingHom.ext hr,
      show P = minpoly A t from rfl, ← minpoly.isIntegrallyClosed_eq_field_fractions K L hit]
    apply minpoly.dvd
    change (Q.map k).eval₂ φ (j t) = 0
    rw [eval₂_map, ← ht, show φ.comp k = l.comp q from RingHom.ext fun a ↦ (hl a).symm,
      ← hom_eval₂, hQ, map_zero]
  have hd := (Polynomial.map_dvd_map k hk ((minpoly.monic hit).map r)).mp hdiv
  have h := map_dvd (constantCoeff : R[X] →+* R) hd
  rw [constantCoeff_apply, coeff_map, constantCoeff_apply, hc] at h
  exact isUnit_of_dvd_one h

end Algebra
#print axioms constant_unit
#print axioms constant_mem
end Q478.Discrepancy56
