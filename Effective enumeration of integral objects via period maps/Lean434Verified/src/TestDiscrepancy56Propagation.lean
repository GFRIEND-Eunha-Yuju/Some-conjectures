import TestDiscrepancy56Norm

/-! Each branch occurs over each point, algebraically and without assuming connectedness. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

variable {X : ComplexVariety} [IsAffine X.scheme] {Z : Scheme.{0}} [IsIntegral Z]
    (hX : X.IsNormal) (Y : BirationalModel X)
    (p : Z ⟶ Y.variety.scheme) [IsFinite p] [IsDominant p]

include hX in
/-- A section nonvanishing on the entire finite fibre at `y` avoids every Stein prime
above the image of `y`. This does not assume flatness, smoothness or connected fibres. -/
theorem avoid (y : Y.variety.scheme) (t : Γ(Z, ⊤)) (ht : p ⁻¹' {y} ⊆ Z.basicOpen t)
    (b : PrimeSpectrum Γ(Z, ⊤)) (hb : b ∈ branches (p ≫ Y.morphism) (Y.morphism y)) :
    t ∉ b.asIdeal := by
  let g := p ≫ Y.morphism
  have := Y.proper
  let W : Y.variety.scheme.Opens := ⟨_, (p.isClosedMap _ (Z.basicOpen t).2.isClosed_compl).isOpen_compl⟩
  have hy : y ∈ W := by
    rintro ⟨z, hz, he⟩
    exact hz (ht he)
  obtain ⟨U, ha, hyU, hu⟩ := exists_isAffineOpen_mem_and_subset hy
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have hs : p ⁻¹ᵁ U ≤ Z.basicOpen t := by
    intro z hz
    exact by_contra fun hc ↦ hu (show p z ∈ U from hz) ⟨z, hc, rfl⟩
  let v := Z.presheaf.map (homOfLE (show p ⁻¹ᵁ U ≤ ⊤ from le_top)).op t
  have hv : IsUnit v := by
    have h := (Z.toRingedSpace.isUnit_res_basicOpen t).map
      (Z.presheaf.map (homOfLE hs).op).hom
    change IsUnit (Z.presheaf.map (homOfLE hs).op
      (Z.presheaf.map (homOfLE (Z.basicOpen_le t)).op t)) at h
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h
    exact h
  let R := Γ(X.scheme, ⊤)
  let K := Y.variety.scheme.functionField
  let α := (functionFieldPullback Y.morphism).comp (X.scheme.germToFunctionField ⊤).hom
  let : Algebra R K := α.toAlgebra
  have : IsIntegrallyClosed R := integrallyClosed_affine_sections X.scheme hX _ (isAffineOpen_top _)
  have : IsFractionRing R X.scheme.functionField :=
    functionField_isFractionRing_of_isAffineOpen X.scheme _ (isAffineOpen_top _)
  have : IsFractionRing R K := by
    let e : X.scheme.functionField ≃ₐ[R] K :=
      { Y.fieldEquiv.toRingEquiv with
        commutes' := fun a ↦ DFunLike.congr_fun Y.induced (X.scheme.germToFunctionField ⊤ a) }
    exact IsFractionRing.of_algEquiv e
  let r := Y.morphism.appTop ≫ Y.variety.scheme.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  have hij (a : R) : Z.germToFunctionField ⊤ (g.appTop a) = functionFieldPullback p (α a) := by
    change _ = functionFieldPullback p (functionFieldPullback Y.morphism (X.scheme.germToFunctionField ⊤ a))
    rw [functionFieldPullback_germ, functionFieldPullback_germ]
    rfl
  have hr (a : R) : Y.variety.scheme.germToFunctionField U (r a) = α a := by
    unfold r
    rw [ConcreteCategory.comp_apply, germToFunctionField_map]
    exact (functionFieldPullback_germ Y.morphism ⊤ a).symm
  have hc := constant_unit (K := K) g.appTop.hom (isIntegral_appTop_of_universallyClosed g) t
    (Z.germToFunctionField ⊤).hom (functionFieldPullback p) hij r.hom
    (Y.variety.scheme.germToFunctionField U).hom (Y.variety.scheme.germToFunctionField_injective U)
    hr (p.app U).hom (p.finite_app U ha).to_isIntegral (Z.germToFunctionField (p ⁻¹ᵁ U)).hom
    (fun a ↦ (functionFieldPullback_germ p U a).symm) v hv (germToFunctionField_map Z _ t)
  let := g.appTop.hom.toAlgebra
  let P := minpoly R t
  let c := P.coeff 0
  change IsUnit (r c) at hc
  have hyc : y ∈ Y.variety.scheme.basicOpen (r c) := by
    rw [Y.variety.scheme.basicOpen_of_isUnit hc]; exact hyU
  unfold r at hyc
  rw [ConcreteCategory.comp_apply, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen_top] at hyc
  intro ht'
  have hc' := constant_mem g.appTop.hom b.asIdeal t ht' P (minpoly.aeval R t)
  have hb' : Spec.map g.appTop b = X.scheme.toSpecΓ (Y.morphism y) := hb
  apply (toSpec_mem c (Y.morphism y)).mp _ hyc.2
  rw [← hb']
  exact hc'

include hX in
/-- Algebraic propagation, even for a finite dominant cover which is not étale. -/
theorem every_point_algebraic (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))
    (y : Y.variety.scheme) (hy : Y.morphism y = x) :
    branches (p ≫ Y.morphism) x = Z.toSpecΓ '' (p ⁻¹' {y}) := by
  have := Y.proper
  subst x
  apply Subset.antisymm
  · intro b hb
    have hm : b.asIdeal.IsMaximal := by
      rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
      rw [branches_eq] at hb
      obtain ⟨z, hz, rfl⟩ := hb
      exact closed_value (p ≫ Y.morphism) _ hx z hz
    have hs : (b.asIdeal : Set Γ(Z, ⊤)) ⊆ ⋃ z ∈ p ⁻¹' {y}, ((Z.toSpecΓ z).asIdeal : Set Γ(Z, ⊤)) := by
      intro t ht
      by_contra h
      apply avoid hX Y p y t _ b hb ht
      intro z hz
      exact by_contra fun hu ↦ h (mem_iUnion₂.mpr ⟨z, hz, (toSpec_mem t z).mpr hu⟩)
    obtain ⟨z, hz, he⟩ := (Ideal.subset_union_prime_finite
      (p.finite_preimage (finite_singleton y)) (f := fun z ↦ (Z.toSpecΓ z).asIdeal)
      (genericPoint Z) (genericPoint Z) (fun _ _ _ _ ↦ inferInstance)).mp hs
    exact ⟨z, hz, PrimeSpectrum.ext (hm.eq_of_le (Z.toSpecΓ z).isPrime.ne_top he).symm⟩
  · rw [branches_eq]
    exact image_mono fun z hz ↦ congrArg Y.morphism (show p z = y from hz)

#print axioms avoid
#print axioms every_point_algebraic
end Q478.Discrepancy56
