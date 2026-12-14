import Q473.CountBridge.SmoothReduced
import Q473.CountBridge.ClosedFibre
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Q473.Division

/-- The vanishing ideal of a closed subset defines a reduced closed subscheme. -/
theorem reduced_closed {X : Scheme.{0}} (Z : Set X) (hZ : IsClosed Z) :
    ∃ (Y : Scheme.{0}) (j : Y ⟶ X), IsClosedImmersion j ∧ Set.range j = Z ∧
      AlgebraicGeometry.IsReduced Y := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨Z, hZ⟩
  refine ⟨I.subscheme, I.subschemeι, inferInstance, I.range_subschemeι, ?_⟩
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr
  intro U
  change X.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(X, U.1) ⧸ I.ideal U)))
  apply (affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced (I.ideal U)).mp
  exact PrimeSpectrum.isRadical_vanishingIdeal (U.2.fromSpec ⁻¹' Z)

/-- A nilpotent after scalar extension vanishes in every closed fibre.
Taking coordinates in a basis of the larger field then detects it over the
original Jacobson ring. -/
private theorem reduced_tensor_field (k K A : Type) [Field k] [CharZero k] [Field K]
    [CommRing A] [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [_root_.IsReduced A] :
    _root_.IsReduced (K ⊗[k] A) := by
  classical
  let b := Module.Free.chooseBasis k K
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  constructor
  intro x hx
  apply (TensorProduct.equivFinsuppOfBasisLeft (N := A) b).injective
  rw [map_zero]
  ext i
  change _ = (0 : A)
  have hJ : (⊥ : Ideal A).jacobson = ⊥ := by
    rw [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_isReduced]
  apply Ideal.mem_bot.mp
  rw [← hJ, Ideal.jacobson, Ideal.mem_sInf]
  intro m hm
  have : m.IsMaximal := hm.2
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have : Algebra.FormallyUnramified k (A ⧸ m) :=
    Algebra.FormallyUnramified.of_isSeparable k (A ⧸ m)
  have : _root_.IsReduced (K ⊗[k] (A ⧸ m)) :=
    Algebra.FormallyUnramified.isReduced_of_field K _
  let q := Ideal.Quotient.mkₐ k m
  let g := Algebra.TensorProduct.map (AlgHom.id K K) q
  have hzero : g x = 0 := IsNilpotent.eq_zero (hx.map g)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = 0
  have hq (y : K ⊗[k] A) :
      q (TensorProduct.equivFinsuppOfBasisLeft b y i) =
        TensorProduct.equivFinsuppOfBasisLeft b (g y) i := by
    induction y with
    | tmul a c => simp [g]
    | add a c ha hc => simp only [map_add, Finsupp.add_apply, ha, hc]
  rw [hq, hzero, map_zero, Finsupp.zero_apply]

private theorem reduced_chart_over_field {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] {R : CommRingCat.{0}} (f : Spec R ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [AlgebraicGeometry.IsReduced (Spec R)] :
    AlgebraicGeometry.IsReduced
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  obtain ⟨φ, rfl : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  let : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp inferInstance
  have : _root_.IsReduced R := (affine_isReduced_iff R).mp inferInstance
  have : _root_.IsReduced (K ⊗[k] R) := reduced_tensor_field k K R
  have : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (K ⊗[k] R))) :=
    (affine_isReduced_iff _).mpr this
  exact isReduced_of_isOpenImmersion ((pullbackSymmetry _ _) ≪≫ pullbackSpecIso k K R).hom

/-- Reduced schemes locally of finite type over a field of characteristic
zero stay reduced after every field extension. -/
theorem geometrically_reduced_of_char_zero {k : Type} [Field k] [CharZero k]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [AlgebraicGeometry.IsReduced X] : GeometricallyReduced f := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ _
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _
    (Scheme.Pullback.openCoverOfLeft X.affineOpenCover.openCover f _)).mpr
  intro i
  change X.affineOpenCover.I₀ at i
  have : IsOpenImmersion (X.affineOpenCover.f i) := X.affineOpenCover.map_prop i
  have : AlgebraicGeometry.IsReduced (Spec (X.affineOpenCover.X i)) :=
    isReduced_of_isOpenImmersion (X.affineOpenCover.f i)
  exact reduced_chart_over_field (K := K) (X.affineOpenCover.f i ≫ f)

/-- In particular, the square of a reduced proper scheme in characteristic
zero is reduced. -/
theorem reduced_square {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [AlgebraicGeometry.IsReduced X] :
    AlgebraicGeometry.IsReduced (pullback f f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := geometrically_reduced_of_char_zero f
  infer_instance

end Q473.Division
