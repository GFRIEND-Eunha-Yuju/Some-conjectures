import Q473.HeightBridge.FunctionField
import Q473.HeightBridge.Homogenize

/-!
# Coordinate algebras of closed affine charts

Take the coordinates Tⱼ on an affine chart to be xⱼ/x₀, including
the redundant coordinate T₀ = 1 if all projective indices are used.
The chart equations give an ideal of the polynomial ring. Its quotient
has the required finite generation and specialization properties.
-/

open CategoryTheory AlgebraicGeometry

namespace Q473.Height

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A closed subscheme of an affine scheme is affine. Composing restriction
with the canonical identification of sections gives the quotient map. -/
theorem affine_chart_quotient {A : CommRingCat.{u}} {Y : Scheme.{u}}
    (ι : Y ⟶ Spec A) [IsClosedImmersion ι] :
    IsAffine Y ∧ Function.Surjective ((Scheme.ΓSpecIso A).inv ≫ ι.appTop) := by
  obtain ⟨hY, hι⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine ι
  exact ⟨hY, hι.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).2⟩

variable {D k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- The images of the variables generate the coordinate algebra. -/
theorem affine_chart_generators (q : MvPolynomial D k →ₐ[k] R)
    (hq : Function.Surjective q) :
    Algebra.adjoin k (Set.range fun j => q (MvPolynomial.X j)) = ⊤ := by
  let S := Algebra.adjoin k (Set.range fun j => q (MvPolynomial.X j))
  have hle : Algebra.adjoin k (Set.range (MvPolynomial.X : D → MvPolynomial D k)) ≤
      S.comap q := by
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    change q (MvPolynomial.X j) ∈ S
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  rw [MvPolynomial.adjoin_range_X] at hle
  apply top_unique
  intro z _
  obtain ⟨p, rfl⟩ := hq z
  exact hle (show p ∈ (⊤ : Subalgebra k (MvPolynomial D k)) from trivial)

theorem affine_chart_finiteType [Finite D] (q : MvPolynomial D k →ₐ[k] R)
    (hq : Function.Surjective q) : Algebra.FiniteType k R :=
  Algebra.FiniteType.of_surjective q hq

/-- Specialization of the affine coordinate algebra at a tuple of ratios
satisfying its defining equations. -/
noncomputable def coordinate_chart_eval (I : Ideal (MvPolynomial D k))
    (x : D → k) (i0 : D)
    (hI : ∀ f ∈ I, MvPolynomial.aeval (fun j => x j / x i0) f = 0) :
    (MvPolynomial D k ⧸ I) →ₐ[k] k :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval (fun j => x j / x i0)) hI

theorem coordinate_chart_eval_X (I : Ideal (MvPolynomial D k))
    (x : D → k) (i0 : D)
    (hI : ∀ f ∈ I, MvPolynomial.aeval (fun j => x j / x i0) f = 0) (j : D) :
    coordinate_chart_eval I x i0 hI (Ideal.Quotient.mkₐ k I (MvPolynomial.X j)) =
      x j / x i0 := by
  change ((coordinate_chart_eval I x i0 hI).comp (Ideal.Quotient.mkₐ k I))
    (MvPolynomial.X j) = _
  unfold coordinate_chart_eval
  rw [Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]

/-- The affine algebra obtained directly from the equations of a chart. -/
theorem quotient_chart_generators (I : Ideal (MvPolynomial D k)) :
    Algebra.adjoin k
      (Set.range fun j => Ideal.Quotient.mkₐ k I (MvPolynomial.X j)) = ⊤ :=
  affine_chart_generators _ (Ideal.Quotient.mkₐ_surjective k I)

/-- Any function field presented by this quotient satisfies both input
conditions for the countable escape and the Jacobian arguments. -/
theorem affine_chart_function_field [Finite D] [NumberField k]
    (q : MvPolynomial D k →ₐ[k] R) (hq : Function.Surjective q)
    (F : Type*) [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
    [Algebra k F] [IsScalarTower k R F] : Countable F ∧ Algebra.EssFiniteType ℚ F := by
  let _ : Algebra.FiniteType k R := affine_chart_finiteType q hq
  exact ⟨functionField_countable k R F, functionField_essFiniteType k R F⟩

end Q473.Height
