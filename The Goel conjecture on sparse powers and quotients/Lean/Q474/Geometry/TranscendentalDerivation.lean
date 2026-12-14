import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Etale.Kaehler

/-!
The coordinate derivative on a simple transcendental extension.
First extend the polynomial derivative to the rational function field by
localization, then transport it along the isomorphism sending X to t.
-/

namespace Q474.Geometry

open KaehlerDifferential
open scoped Polynomial nonZeroDivisors

/-- The base change formula for differentials extends a derivation with
values in the target ring across a formally étale map. -/
theorem exists_extension_derivation_formallyEtale
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallyEtale S T] (d : Derivation R S T) :
    ∃ E : Derivation R T T, ∀ x, E (algebraMap S T x) = d x := by
  let f := (d.liftKaehlerDifferential.liftBaseChange T).comp
    (tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap
  refine ⟨f.compDer (D R T), fun x => ?_⟩
  change d.liftKaehlerDifferential.liftBaseChange T
    ((tensorKaehlerEquivOfFormallyEtale R S T).symm (D R T (algebraMap S T x))) = d x
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  change (1 : T) • d.liftKaehlerDifferential (D R S x) = d x
  rw [one_smul, Derivation.liftKaehlerDifferential_comp_D]

theorem exists_derivation_ratFunc (L : Type*) [Field L] :
    ∃ d : Derivation L (RatFunc L) (RatFunc L), d RatFunc.X = 1 := by
  let _ : Algebra.FormallyEtale L[X] (RatFunc L) :=
    Algebra.FormallyEtale.of_isLocalization L[X]⁰
  obtain ⟨d, hd⟩ := exists_extension_derivation_formallyEtale
    (Polynomial.mkDerivation L (1 : RatFunc L))
  refine ⟨d, ?_⟩
  rw [← RatFunc.algebraMap_X, hd, Polynomial.mkDerivation_X]

/-- Transport along an algebra isomorphism preserves the value one at a
chosen generator. -/
theorem exists_derivation_of_algEquiv {L A B : Type*} [Field L] [Field A] [Field B]
    [Algebra L A] [Algebra L B] (e : A ≃ₐ[L] B)
    (d : Derivation L A A) (b : B) (hb : d (e.symm b) = 1) :
    ∃ E : Derivation L B B, E b = 1 := by
  let f : B →ₗ[L] B :=
    e.toLinearEquiv.toLinearMap.comp (d.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap)
  have h (x y : B) : f (x * y) = x • f y + y • f x := by
    change e (d (e.symm (x * y))) = x • e (d (e.symm y)) + y • e (d (e.symm x))
    simp only [map_mul, d.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  refine ⟨Derivation.mk' f h, ?_⟩
  change e (d (e.symm b)) = 1
  rw [hb, map_one]

/-- The generator of a simple transcendental field extension admits a
derivation taking the value one. -/
theorem exists_derivation_adjoin_transcendental (L : Type*) [Field L]
    {F : Type*} [Field F] [Algebra L F] (t : F) (ht : Transcendental L t) :
    ∃ d : Derivation L (IntermediateField.adjoin L {t}) (IntermediateField.adjoin L {t}),
      d (IntermediateField.AdjoinSimple.gen L t) = 1 := by
  obtain ⟨d, hd⟩ := exists_derivation_ratFunc L
  apply exists_derivation_of_algEquiv (RatFunc.algEquivOfTranscendental t ht) d
  rw [RatFunc.algEquivOfTranscendental_symm_gen, hd]

end Q474.Geometry
