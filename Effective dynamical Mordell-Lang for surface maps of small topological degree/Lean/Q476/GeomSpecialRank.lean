import Mathlib
import Q476.GeomRestrictionRank

/-!
# Q476. Comparing degrees in given generic and specialized fields

The four fields may be supplied in arbitrary presentations. Quotienting
by the specialization kernels identifies the two residue fields with
the given fields of fractions on the special locus.
-/

namespace Q476.GeomSpecialRank

open GeomRestrictionRank

local instance kernel_prime {R H : Type*} [CommRing R] [Field H] (f : R →+* H) :
    (RingHom.ker f).IsPrime :=
  RingHom.ker_isPrime f

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    {F E G M : Type*} [Field F] [Field E] [Field G] [Field M]

/-- The extension of an injective map to a field of fractions is an
isomorphism when every element of the target is a quotient of two images. -/
theorem fraction_equiv (D : Type*) [Field D] [Algebra A D] [IsFractionRing A D]
    (a : A →+* F) (ha : Function.Injective a)
    (fa : ∀ z : F, ∃ x y : A, z = a x / a y) :
    ∃ e : D ≃+* F, ∀ x : A, e (algebraMap A D x) = a x := by
  let ψ : D →+* F := IsFractionRing.lift ha
  have he (x : A) : ψ (algebraMap A D x) = a x :=
    IsFractionRing.lift_algebraMap ha x
  have hsurj : Function.Surjective ψ := by
    intro z
    obtain ⟨x, y, hz⟩ := fa z
    refine ⟨algebraMap A D x / algebraMap A D y, ?_⟩
    rw [map_div₀, he, he, ← hz]
  exact ⟨RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩, he⟩

/-- No injectivity is required of the specialization map. -/
theorem residue_equiv (b : A →+* G) (fb : ∀ z : G, ∃ x y : A, z = b x / b y) :
    ∃ e : (RingHom.ker b).ResidueField ≃+* G,
      ∀ x : A, e (algebraMap A (RingHom.ker b).ResidueField x) = b x := by
  have hfrac : ∀ z : G, ∃ x y : A ⧸ RingHom.ker b,
      z = RingHom.kerLift b x / RingHom.kerLift b y := by
    intro z
    obtain ⟨x, y, h⟩ := fb z
    exact ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ y, h⟩
  obtain ⟨e, he⟩ := fraction_equiv (RingHom.ker b).ResidueField
    (RingHom.kerLift b) (RingHom.kerLift_injective b) hfrac
  exact ⟨e, fun x => he (Ideal.Quotient.mk _ x)⟩

variable [Algebra F E] [Algebra G M]

/-- The two rows of the specialization diagram determine their scalar
structures by the indicated embeddings of fields. -/
theorem finrank_bound (ι : A →+* B) (i : B →+* E) (σ : B →+* M)
    (a : A →+* F) (b : A →+* G)
    [ValuationRing (Localization.AtPrime (RingHom.ker b))]
    (hi : Function.Injective i) (ha : Function.Injective a)
    (generic : ∀ x, i (ι x) = algebraMap F E (a x))
    (special : ∀ x, σ (ι x) = algebraMap G M (b x))
    (fa : ∀ z : F, ∃ x y : A, z = a x / a y)
    (fi : ∀ z : E, ∃ x y : B, z = i x / i y)
    (fb : ∀ z : G, ∃ x y : A, z = b x / b y)
    (fσ : ∀ z : M, ∃ x y : B, z = σ x / σ y)
    (hpos : 0 < Module.finrank F E) :
    0 < Module.finrank G M ∧ Module.finrank G M ≤ Module.finrank F E := by
  have hι : Function.Injective ι := by
    intro x y h
    apply ha
    apply (algebraMap F E).injective
    rw [← generic, ← generic, h]
  have hpq : RingHom.ker b = (RingHom.ker σ).comap ι := by
    apply Ideal.ext
    intro x
    rw [RingHom.mem_ker, Ideal.mem_comap, RingHom.mem_ker, special]
    constructor
    · intro h
      rw [h, map_zero]
    · exact fun h => (algebraMap G M).injective (h.trans (map_zero _).symm)
  letI := (fractionMap ι hι).toAlgebra
  letI := (Ideal.ResidueField.map (RingHom.ker b) (RingHom.ker σ) ι hpq).toAlgebra
  have hgeneric : Module.finrank (FractionRing A) (FractionRing B) = Module.finrank F E := by
    obtain ⟨e, he⟩ := fraction_equiv (FractionRing A) a ha fa
    obtain ⟨f, hf⟩ := fraction_equiv (FractionRing B) i hi fi
    apply Algebra.finrank_eq_of_equiv_equiv e f
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    change algebraMap F E (e (algebraMap A (FractionRing A) x)) =
      f (fractionMap ι hι (algebraMap A (FractionRing A) x))
    rw [he, fractionMap_apply, hf, generic]
  have hspecial : Module.finrank (RingHom.ker b).ResidueField (RingHom.ker σ).ResidueField =
      Module.finrank G M := by
    obtain ⟨e, he⟩ := residue_equiv b fb
    obtain ⟨f, hf⟩ := residue_equiv σ fσ
    apply Algebra.finrank_eq_of_equiv_equiv e f
    apply IsFractionRing.ringHom_ext (A := A ⧸ RingHom.ker b)
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change algebraMap G M (e (algebraMap A (RingHom.ker b).ResidueField x)) =
      f (Ideal.ResidueField.map (RingHom.ker b) (RingHom.ker σ) ι hpq
        (algebraMap A (RingHom.ker b).ResidueField x))
    rw [he, Ideal.ResidueField.map_algebraMap, hf, special]
  have hfin : FiniteDimensional (FractionRing A) (FractionRing B) :=
    Module.finite_of_finrank_pos (by rw [hgeneric]; exact hpos)
  obtain ⟨hres, hle⟩ := GeomRestrictionRank.finite_and_finrank_le
    (RingHom.ker b) (RingHom.ker σ) ι hι hpq hfin
  haveI : FiniteDimensional (RingHom.ker b).ResidueField (RingHom.ker σ).ResidueField := hres
  rw [← hspecial, ← hgeneric]
  exact ⟨Module.finrank_pos, hle⟩

end Q476.GeomSpecialRank
