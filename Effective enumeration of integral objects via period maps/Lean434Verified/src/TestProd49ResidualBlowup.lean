import TestProd49Residual

/-! # Cartier divisors pulled back along a blowup

On the standard `a`-chart the coordinate ring is a subring of `R[1/a]`.
A regular element of `R` stays regular in the localization by flatness,
then in the subring by injectivity. This argument also covers the empty
chart. No flatness of the blowup is asserted. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped nonZeroDivisors
set_option autoImplicit false

namespace Positive.Whole.Prod49

universe u
variable {X Y Z : Scheme.{u}} {I C M : X.IdealSheafData} {p : Y ⟶ X} {q : Z ⟶ X}

section Chart
variable {R : Type u} [CommRing R] {A : Ideal R} {a d : R}

/-- Choose the concrete blowup algebra inside the localization at `a`. -/
theorem exists_regular_chart (ha : a ∈ A) (hd : d ∈ R⁰) :
    ∃ (B : Type u) (_ : CommRing B) (φ : R →+* B), IsBlowupRing A a φ ∧ φ d ∈ B⁰ := by
  let ψ := algebraMap R (Localization.Away a)
  have hψ : ψ d ∈ (Localization.Away a)⁰ :=
    nonZeroDivisors_flat ψ (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat _ (Submonoid.powers a))) hd
  refine ⟨_, _, IsBlowupRing.toSubring ψ ha,
    IsBlowupRing.isBlowupRing_toSubring ψ ha (IsLocalization.Away.algebraMap_isUnit a) ?_, ?_⟩
  · intro b hb
    obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalization.map_eq_zero_iff (.powers a) _ _).mp hb
    exact ⟨n, e⟩
  · refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ Subtype.ext ?_
    exact mem_nonZeroDivisors_iff_left.mp hψ _ (congrArg Subtype.val hx)

/-- Check on a covering family of the standard affine charts of a blowup. -/
theorem isCartier_comap_blowup_sp {f : Y ⟶ Sp R} (hp : (Sp.ideal A).IsBlowup f)
    (hd : d ∈ R⁰) : ((Sp.ideal (Ideal.span {d})).comap f).IsCartier := by
  apply isCartier_of_openImmersion
  intro y
  have e : Ideal.span (Set.range fun i : A ↦ i.1) = A := by simp
  obtain ⟨i, hi⟩ := (hp.stdChart_isOpenCover _ e).exists_mem y
  obtain ⟨B, _, φ, hφ, hr⟩ := exists_regular_chart i.2 hd
  refine ⟨Sp B, hp.chartSpec hφ, inferInstance, ?_, ?_⟩
  · rw [hp.range_chartSpec hφ]
    exact hi
  · rw [← comap_comp, hp.chartSpec_fac, Sp.comap_ideal, Ideal.map_span, Set.image_singleton]
    exact Sp.isCartier_ideal _ ⟨_, hr, rfl⟩

end Chart

theorem isCartier_comap_blowup_affine [IsAffine X] (hp : M.IsBlowup p)
    (hC : PrincipalCartier (C.ideal ⟨⊤, isAffineOpen_top _⟩)) : (C.comap p).IsCartier := by
  obtain ⟨d, hd, e⟩ := hC
  have h := isCartier_comap_blowup_sp hp.comp_toSpecΓ hd
  rw [← e, comap_comp, comap_toSpecΓ_ideal] at h
  exact h

/-- Unlike arbitrary morphisms, blowups preserve effective Cartier divisors.
Only the restriction to an affine open and the localization above use flatness. -/
theorem isCartier_comap_blowup (hp : M.IsBlowup p) (hC : C.IsCartier) :
    (C.comap p).IsCartier := by
  apply isCartier_of_openImmersion
  intro y
  obtain ⟨U, hy, d, hd, e⟩ := isCartier_iff.mp hC (p y)
  let V := p ⁻¹ᵁ U.1
  refine ⟨V, V.ι, inferInstance, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  rw [← comap_comp, ← morphismRestrict_ι p U.1, comap_comp]
  have : IsAffine U.1.toScheme := U.2
  apply isCartier_comap_blowup_affine (hp.restrict U.1)
  have h : (⊤ : U.1.toScheme.Opens) ≤ U.1.ι ⁻¹ᵁ U.1 := fun x _ ↦ x.2
  rw [ideal_comap C U.1.ι U _ h]
  exact PrincipalCartier.map ⟨d, hd, e⟩ _ (U.1.ι.flat_appLE U.2 (isAffineOpen_top _) h)

variable [IsLocallyNoetherian X]

/-- Removing the common Cartier factor costs no extra pullback hypothesis. -/
theorem isCartier_of_residual_dvd (hC : C.IsCartier) (hp : M.IsBlowup p)
    (d : residual I C ∣ M) : (I.comap p).IsCartier :=
  isCartier_of_residual_dvd_of_comap hC hp d (isCartier_comap_blowup hp hC)

/-- Any blowup whose centre has the residual ideal as a factor dominates
any specified model of the original blowup. -/
def residualLift (hC : C.IsCartier) (hp : M.IsBlowup p) (hq : I.IsBlowup q)
    (d : residual I C ∣ M) : Y ⟶ Z :=
  hq.lift p (isCartier_of_residual_dvd hC hp d)

@[reassoc]
theorem residualLift_fac (hC : C.IsCartier) (hp : M.IsBlowup p) (hq : I.IsBlowup q)
    (d : residual I C ∣ M) : residualLift hC hp hq d ≫ q = p :=
  hq.lift_fac p (isCartier_of_residual_dvd hC hp d)

theorem residualLift_unique (hC : C.IsCartier) (hp : M.IsBlowup p) (hq : I.IsBlowup q)
    (d : residual I C ∣ M) (g : Y ⟶ Z) (hg : g ≫ q = p) : g = residualLift hC hp hq d :=
  hq.unique (isCartier_of_residual_dvd hC hp d) hg (residualLift_fac hC hp hq d)

end Positive.Whole.Prod49
