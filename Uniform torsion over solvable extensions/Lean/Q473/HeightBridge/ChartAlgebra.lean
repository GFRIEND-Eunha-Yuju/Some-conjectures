import Q473.HeightBridge.ChartCoordinates

/-!
# Algebra of the coordinate charts

In the localization, evaluating a homogeneous polynomial on the coordinate
ratios and multiplying by the appropriate power of the chart variable
recovers its image in the homogeneous coordinate ring. This proves both
generation and the vanishing of the defining equations.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial

namespace Q473.Height

attribute [local instance] MvPolynomial.gradedAlgebra

section Algebra
variable {D k R S : Type} [Field k] [CommRing R] [Algebra k R] [CommRing S]
    (g : D → R) (u : R →+* S) (t : MvPolynomial D k →+* S)
    (i : D) (hc : ∀ c, u (algebraMap k R c) = t (C c))
    (hr : ∀ j, u (g j) * t (X i) = t (X j))

include hc hr in
theorem chart_polynomial_identity {N : MvPolynomial D k} {d : ℕ}
    (hn : N.IsHomogeneous d) : u (aeval g N) * t (X i) ^ d = t N := by
  let coeff := t.comp (C : k →+* MvPolynomial D k)
  let y : D → S := fun j => u (g j)
  have h₁ : (eval (t (X i) • y)).comp (MvPolynomial.map coeff) = t := by
    ext
    · simp [coeff]
    · simp [y, mul_comm (t (X i)), hr]
  have h₂ : (eval y).comp (MvPolynomial.map coeff) = u.comp (aeval g).toRingHom := by
    ext <;> simp [coeff, y, hc]
  have h : eval (t (X i) • y) (MvPolynomial.map coeff N) = t N :=
    DFunLike.congr_fun h₁ N
  have hy : eval y (MvPolynomial.map coeff N) = u (aeval g N) := DFunLike.congr_fun h₂ N
  rw [(hn.map coeff).eval_smul, hy, mul_comm] at h
  exact h

include hc hr in
theorem chart_polynomial_vanish (hunit : IsUnit (t (X i))) (hu : Function.Injective u)
    (s : R →+* k) (hs : ∀ c : k, s (algebraMap k R c) = c)
    (I : Ideal (MvPolynomial D k)) (hI : I.IsHomogeneous (homogeneousSubmodule D k))
    (ht : ∀ N ∈ I, t N = 0) :
    ∀ (c : k) (N : MvPolynomial D k), N ∈ I → eval (c • fun j => s (g j)) N = 0 := by
  classical
  let y : D → k := fun j => s (g j)
  have hy : eval y = s.comp (aeval g).toRingHom := by
    ext <;> simp [y, hs]
  have hz {N : MvPolynomial D k} {d : ℕ} (hn : N.IsHomogeneous d) (h : N ∈ I) :
      eval y N = 0 := by
    have ha : aeval g N = 0 := by
      apply hu
      apply (hunit.pow d).mul_left_inj.mp
      rw [chart_polynomial_identity g u t i hc hr hn, ht N h, map_zero, zero_mul]
    rw [hy, RingHom.comp_apply]
    change s (aeval g N) = 0
    rw [ha, map_zero]
  intro c N hN
  change eval (c • y) N = 0
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule D k) N, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  have hd : (DirectSum.decompose (homogeneousSubmodule D k) N d : MvPolynomial D k).IsHomogeneous d :=
    (DirectSum.decompose (homogeneousSubmodule D k) N d).property
  rw [hd.eval_smul, hz hd (hI d hN), mul_zero]

end Algebra

variable {k D : Type} [Field k] (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)] (i : D)

abbrev coordinateLocalization :=
  Localization.Away (Ideal.Quotient.mkₐ k I (X i))

def coordinateSectionHom : Γ(Proj (quotientPieces I), coordinateOpen I i) →+*
    coordinateLocalization I i :=
  (algebraMap (HomogeneousLocalization.Away (quotientPieces I)
    (Ideal.Quotient.mkₐ k I (X i))) (coordinateLocalization I i)).comp
    (Proj.basicOpenIsoAway (quotientPieces I) _
      (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos).inv.hom

def coordinatePolynomialHom : MvPolynomial D k →+* coordinateLocalization I i :=
  (algebraMap (MvPolynomial D k ⧸ I) (coordinateLocalization I i)).comp (Ideal.Quotient.mk I)

theorem coordinateSection_injective : Function.Injective (coordinateSectionHom I i) := by
  let b := Proj.basicOpenIsoAway (quotientPieces I) _
    (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos
  intro f g h
  apply (ConcreteCategory.bijective_of_isIso b.inv).1
  exact HomogeneousLocalization.val_injective _ h

theorem coordinatePolynomial_unit : IsUnit (coordinatePolynomialHom I i (X i)) :=
  IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mkₐ k I (X i))

section Generators
variable [Algebra k Γ(Proj (quotientPieces I), coordinateOpen I i)]
    (g : D → Γ(Proj (quotientPieces I), coordinateOpen I i))
    (hc : ∀ c : k, coordinateSection I i (algebraMap k _ c) =
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (C c)))
    (hr : ∀ j, coordinateSection I i (g j) *
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (X i)) =
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (X j)))

include hr in
theorem coordinate_self : g i = 1 := by
  apply coordinateSection_injective I i
  apply (coordinatePolynomial_unit I i).mul_left_inj.mp
  rw [map_one, one_mul]
  exact hr i

include hc hr in
theorem coordinate_generators : Algebra.adjoin k (Set.range g) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  apply top_unique
  intro z _
  obtain ⟨d, N, hn, he⟩ := graded_section_fraction (quotientPieces I) (Ideal.Quotient.mkₐ k I)
    (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos (fun _ => le_rfl) z
  rw [one_mul] at hn
  refine ⟨N, ?_⟩
  apply coordinateSection_injective I i
  apply ((coordinatePolynomial_unit I i).pow d).mul_left_inj.mp
  rw [map_pow] at he
  exact (chart_polynomial_identity g (coordinateSectionHom I i) (coordinatePolynomialHom I i)
    i hc hr hn).trans he.symm

include hc hr in
theorem coordinate_point_vanish (hI : I.IsHomogeneous (homogeneousSubmodule D k))
    (s : Γ(Proj (quotientPieces I), coordinateOpen I i) →+* k)
    (hs : ∀ c : k, s (algebraMap k _ c) = c) :
    ∀ (c : k) (N : MvPolynomial D k), N ∈ I → eval (c • fun j => s (g j)) N = 0 := by
  apply chart_polynomial_vanish g (coordinateSectionHom I i) (coordinatePolynomialHom I i)
    i hc hr (coordinatePolynomial_unit I i) (coordinateSection_injective I i) s hs I hI
  intro N hN
  unfold coordinatePolynomialHom
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hN, map_zero]

end Generators
end Q473.Height
