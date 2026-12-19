import TestPower60Fermat
import TestPower60FermatBasis
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Finiteness, flatness and surjectivity of the projective coordinate power map.
The proof uses the actual section homomorphisms, not just the effect on points. -/
noncomputable section
namespace Q478.Power60.Fermat
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open AlgebraicGeometry.PSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem on_affine {X Y : Scheme.{0}} (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (eq : f ⁻¹ᵁ U = V)
    (h : (f.appLE U V eq.ge).hom.Finite ∧ (f.appLE U V eq.ge).hom.FaithfullyFlat) :
    IsFinite (f ∣_ U) ∧ Flat (f ∣_ U) ∧ Surjective (f ∣_ U) := by
  subst V
  have : IsAffine U.toScheme := hU
  have : IsAffine (f ⁻¹ᵁ U).toScheme := hV
  rw [← Scheme.Hom.resLE_eq_morphismRestrict f]
  let e := arrowResLEAppIso f U (f ⁻¹ᵁ U) le_rfl
  refine ⟨(HasAffineProperty.iff_of_isAffine (P := @IsFinite)).mpr
    ⟨inferInstance, (RingHom.finite_respectsIso.arrow_mk_iso_iff e).mpr h.1⟩,
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mpr ?_⟩
  exact (RingHom.FaithfullyFlat.respectsIso.arrow_mk_iso_iff e).mpr h.2

variable {ι : Type} [Finite ι] {n : ℕ} (hn : 0 < n)

/-- The basis on `Uᵢ` is indexed by one exponent in `Fin n` per ratio variable. -/
def chartBasis (i : ι) :
    letI := ((power ι n).appLE (chart i) (chart i) (preimage hn i).ge).hom.toAlgebra
    @Module.Basis ({j : ι // j ≠ i} → Fin n) Γ(PSpace ι, chart i) Γ(PSpace ι, chart i)
      _ _ Algebra.toModule := by
  letI := ((power ι n).appLE (chart i) (chart i) (preimage hn i).ge).hom.toAlgebra
  exact powerBasis (chartEquiv i) (chartEquiv i) hn (app_expand hn i)

theorem chartBasis_apply (i : ι) (r : {j : ι // j ≠ i} → Fin n) :
    chartBasis hn i r = chartEquiv i (MvPolynomial.monomial (box r) 1) := by
  let alg := ((power ι n).appLE (chart i) (chart i) (preimage hn i).ge).hom.toAlgebra
  exact powerBasis_apply (chartEquiv i) (chartEquiv i) hn (app_expand hn i) r

theorem chart_finite_faithfullyFlat (i : ι) :
    ((power ι n).appLE (chart i) (chart i) (preimage hn i).ge).hom.Finite ∧
    ((power ι n).appLE (chart i) (chart i) (preimage hn i).ge).hom.FaithfullyFlat :=
  finite_faithfullyFlat (chartEquiv i) (chartEquiv i) hn _ (app_expand hn i)

include hn in
/-- Every positive power gives a finite faithfully flat cover, already over ℤ. -/
theorem finite_flat_surjective :
    IsFinite (power ι n) ∧ Flat (power ι n) ∧ Surjective (power ι n) := by
  have h (i : ι) := on_affine (power ι n) (isAffineOpen_chart i) (isAffineOpen_chart i)
    (preimage hn i) (chart_finite_faithfullyFlat hn i)
  exact ⟨IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) chart iSup_chart (fun i ↦ (h i).1),
    IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Flat) chart iSup_chart (fun i ↦ (h i).2.1),
    IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Surjective) chart iSup_chart (fun i ↦ (h i).2.2)⟩

#print axioms chartBasis
#print axioms chartBasis_apply
#print axioms chart_finite_faithfullyFlat
#print axioms finite_flat_surjective
end Q478.Power60.Fermat
