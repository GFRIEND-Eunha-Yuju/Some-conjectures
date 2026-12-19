import Mathlib.NumberTheory.FunctionField
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Analysis.Complex.Basic

/-! A codimension-one place by normalizing the affine line over a field of constants
of transcendence degree one less. No projective model or valuation composition is needed. -/
noncomputable section
namespace Positive.Active.Deng.ValPoint55
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false

variable (k F : Type) [Field k] [Field F] [Algebra k F]

/-- A closed point of a normal affine curve gives a DVR in the given fraction field. -/
private theorem on_curve (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra k A] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    [Algebra.FiniteType k A] (hn : ¬ IsField A) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra k R) (_ : Algebra R F), IsFractionRing R F ∧ IsScalarTower k R F ∧
        Module.Finite k (ResidueField R) := by
  obtain ⟨P,hP⟩ := Ideal.exists_maximal A
  have hne := Ring.ne_bot_of_isMaximal_of_not_isField hP hn
  let R := Localization.AtPrime P
  have hD : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hne R
  have hu (y : P.primeCompl) : IsUnit (algebraMap A F y.val) :=
    IsLocalization.map_units F (⟨y.val, P.primeCompl_le_nonZeroDivisors y.property⟩ : A⁰)
  let f : R →ₐ[A] F := IsLocalization.liftAlgHom (M := P.primeCompl)
    (f := Algebra.ofId A F) hu
  let : Algebra R F := f.toAlgebra
  have : IsScalarTower A R F := IsScalarTower.of_algHom f
  have : IsScalarTower k R F := IsScalarTower.to₁₃₄ k A R F
  have : IsFractionRing R F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl R F
  have : Algebra.FiniteType k P.ResidueField :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hf := finite_of_finite_type_of_isJacobsonRing k P.ResidueField
  exact ⟨R, inferInstance, inferInstance, hD, inferInstance, inferInstance,
    inferInstance, inferInstance, hf⟩

/-- For transcendence degree one the normalized polynomial ring is Dedekind. -/
private theorem curve_place [CharZero k] [Algebra.EssFiniteType k F]
    (h : Algebra.trdeg k F = 1) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra k R) (_ : Algebra R F), IsFractionRing R F ∧ IsScalarTower k R F ∧
        Module.Finite k (ResidueField R) := by
  have : Algebra.Transcendental k F := trdeg_ne_zero_iff.mp (h ▸ one_ne_zero)
  obtain ⟨t,ht⟩ := Algebra.Transcendental.transcendental (R := k) (A := F)
  let e : k⟮X⟯ →ₐ[k] F := IsFractionRing.liftAlgHom (transcendental_iff_injective.mp ht)
  let : Algebra k⟮X⟯ F := e.toAlgebra
  have : IsScalarTower k k⟮X⟯ F := IsScalarTower.of_algHom e
  let : Algebra k[X] F := Algebra.compHom F (algebraMap k[X] k⟮X⟯)
  have : IsScalarTower k[X] k⟮X⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k[X] F := IsScalarTower.to₁₂₄ k k[X] k⟮X⟯ F
  have hr : Algebra.trdeg k k⟮X⟯ = 1 := by
    have : FaithfulSMul k[X] k⟮X⟯ :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective k[X] k⟮X⟯)
    have ha := IsLocalization.isAlgebraic k⟮X⟯ (nonZeroDivisors k[X])
    rw [← trdeg_add_eq k k[X], trdeg_eq_zero_iff.mpr ha, add_zero, Polynomial.trdeg_of_isDomain]
  have : Algebra.IsAlgebraic k⟮X⟯ F := by
    apply trdeg_eq_zero_iff.mp
    have he := trdeg_add_eq k k⟮X⟯ (A := F)
    rw [hr, h, add_comm] at he
    exact Cardinal.add_one_inj.mp (he.trans (zero_add 1).symm)
  have : Algebra.EssFiniteType k⟮X⟯ F := Algebra.EssFiniteType.of_comp k _ _
  have : FunctionField k F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let A := FunctionField.ringOfIntegers k F
  have : Module.Finite k[X] A := ⟨IsNoetherian.noetherian ⊤⟩
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  exact on_curve k F A (FunctionField.ringOfIntegers.not_isField k F)

/-- Retain exactly `d` members of a transcendence basis. -/
private theorem constants [Algebra.EssFiniteType k F] {d : ℕ}
    (h : Algebra.trdeg k F = (d : Cardinal) + 1) :
    ∃ K : IntermediateField k F, Algebra.EssFiniteType k K ∧
      Algebra.trdeg k K = d ∧ Algebra.trdeg K F = 1 := by
  classical
  obtain ⟨s,hs⟩ := exists_finset_isTranscendenceBasis k F
  have hs' : s.card = d+1 := by
    have he := hs.cardinalMk_eq_trdeg.trans h
    apply Nat.cast_injective (R := Cardinal)
    simpa [Cardinal.mk_fintype] using he
  obtain ⟨t,ht,htd⟩ := Finset.exists_subset_card_eq (s := s) (n := d) (by omega)
  let K := IntermediateField.adjoin k (t : Set F)
  have hi : AlgebraicIndependent k ((↑) : t → F) :=
    AlgebraicIndependent.mono (Finset.coe_subset.mpr ht) hs.1
  have ht' : Algebra.trdeg k (Algebra.adjoin k (t : Set F)) = d := by
    have he := hi.aevalEquiv.trdeg_eq
    have eq := congrArg (fun S : Set F => Algebra.trdeg k (Algebra.adjoin k S))
      (Subtype.range_coe (s := (t : Set F)))
    rw [MvPolynomial.trdeg_of_isDomain] at he
    simpa [Cardinal.mk_fintype, htd] using (he.trans eq).symm
  have hd : Algebra.trdeg k K = d := by
    have ha : Algebra.IsAlgebraic (Algebra.adjoin k (t : Set F)) K := inferInstance
    rw [← trdeg_add_eq k (Algebra.adjoin k (t : Set F)), trdeg_eq_zero_iff.mpr ha, add_zero, ht']
  refine ⟨K, IntermediateField.essFiniteType_iff.mpr ⟨t,rfl⟩, hd, ?_⟩
  have he := trdeg_add_eq k K (A := F)
  rw [hd, h, add_comm, add_comm (d : Cardinal)] at he
  exact (Cardinal.add_nat_inj d).mp he

/-- A divisorial DVR for any finitely generated field extension in characteristic zero.
The scalar tower is part of the conclusion, and `F` itself is the fraction field. -/
theorem exists_dvr [CharZero k] [Algebra.EssFiniteType k F] {d : ℕ}
    (h : Algebra.trdeg k F = (d : Cardinal) + 1) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra k R) (_ : Algebra R F), IsFractionRing R F ∧ IsScalarTower k R F ∧
        Algebra.EssFiniteType k (ResidueField R) ∧ Algebra.trdeg k (ResidueField R) = d := by
  obtain ⟨K, hfin, hd, h1⟩ := constants k F h
  have : CharZero K := Algebra.charZero_of_charZero k K
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp k K F
  obtain ⟨R, cr, dom, dvr, a, b, frac, tower, fin⟩ := curve_place K F h1
  let : Algebra k R := Algebra.compHom R (algebraMap k K)
  have : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R F := IsScalarTower.to₁₃₄ k K R F
  have : IsScalarTower k K (ResidueField R) := IsScalarTower.to₁₂₄ k K R _
  refine ⟨R, cr, dom, dvr, inferInstance, b, frac, inferInstance,
    Algebra.EssFiniteType.comp k K _, ?_⟩
  rw [← trdeg_add_eq k K, trdeg_eq_zero_iff.mpr (Algebra.IsAlgebraic.of_finite K (ResidueField R)),
    add_zero, hd]

/-- The complex case in the form needed to iterate along a flag. -/
theorem exists_complex_dvr (L : Type) [Field L] [Algebra ℂ L] [Algebra.EssFiniteType ℂ L]
    {d : ℕ} (h : Algebra.trdeg ℂ L = (d : Cardinal) + 1) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra ℂ R) (_ : Algebra R L), IsFractionRing R L ∧ IsScalarTower ℂ R L ∧
        Algebra.EssFiniteType ℂ (ResidueField R) ∧ Algebra.trdeg ℂ (ResidueField R) = d :=
  exists_dvr ℂ L h

end Positive.Active.Deng.ValPoint55
