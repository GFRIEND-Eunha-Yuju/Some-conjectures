import TestVanish57Hartogs

/-! Compare the *full* OAI section spaces with evaluation ideals, then take the
actual quotient by the critical subspace. Neither space has to be finite dimensional. -/
noncomputable section
namespace Q478.Vanish57
open AlgebraicGeometry CategoryTheory Set Q478.Discrepancy56
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 500000

variable (V : ComplexVariety)

abbrev H0 (D : WeilDivisor V.scheme) := sectionSpace V (rationalize V.scheme D)

/-- Dimension of H⁰(D) modulo its sections also lying in H⁰(C). -/
def jumpRank (D C : WeilDivisor V.scheme) : ℕ :=
  Module.finrank ℂ (H0 V D ⧸ (H0 V C).comap (H0 V D).subtype)

section Linear
variable {A : Type} [CommRing A] [Algebra ℂ A] (i : A →+* Γ(V.scheme, ⊤))
    (j : A →ₗ[ℂ] V.scheme.functionField) (hj : Function.Injective j)
    (he : ∀ s, j s = V.scheme.germToFunctionField ⊤ (i s))

include he in
lemma sectionSpace_eq (D : WeilDivisor V.scheme) (I : Ideal A)
    (hgen : ∀ u ∈ divisorialSections V.scheme (rationalize V.scheme D),
      ∃ s, j s = (u : V.scheme.functionField))
    (hi : ∀ s, passes D (i s) ↔ s ∈ I) :
    H0 V D = (I.restrictScalars ℂ).map j := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨s,hs⟩ := hgen u hu
    refine ⟨s, (hi s).mp (Or.inr ?_), hs⟩
    rw [he] at hs
    intro F
    rw [hs]
    simpa [rationalize] using hu F
  · rintro _ ⟨s, hs, rfl⟩
    rw [he]
    by_cases h : i s = 0
    · rw [h, map_zero]; exact Submodule.zero_mem _
    exact Submodule.subset_span (mem_image_of_mem _ ((passes_iff D (i s) h).mp ((hi s).mpr hs)))

include hj he in
lemma rank_comparison (D C : WeilDivisor V.scheme) (I : Ideal A)
    (hd : ∀ u ∈ divisorialSections V.scheme (rationalize V.scheme D),
      ∃ s, j s = (u : V.scheme.functionField))
    (hc : ∀ u ∈ divisorialSections V.scheme (rationalize V.scheme C),
      ∃ s, j s = (u : V.scheme.functionField))
    (hbefore : ∀ s, passes D (i s)) (hat : ∀ s, passes C (i s) ↔ s ∈ I) :
    jumpRank V D C = Module.finrank ℂ (A ⧸ I) := by
  have hD := sectionSpace_eq V i j he D ⊤ hd (fun s ↦ iff_of_true (hbefore s) trivial)
  have hC := sectionSpace_eq V i j he C I hc hat
  have hjD (a : A) : j a ∈ H0 V D := hD.symm ▸ (show j a ∈
      ((⊤ : Ideal A).restrictScalars ℂ).map j from ⟨a, trivial, rfl⟩)
  let l := j.codRestrict (H0 V D) hjD
  let B := (H0 V C).comap (H0 V D).subtype
  let f := B.mkQ.comp l
  have sur : Function.Surjective f := by
    apply B.mkQ_surjective.comp
    rintro ⟨v, hv⟩
    rw [hD] at hv
    obtain ⟨a, _, rfl⟩ := hv
    exact ⟨a, rfl⟩
  have hk : LinearMap.ker f = I.restrictScalars ℂ := by
    ext a
    rw [LinearMap.mem_ker, show f a = B.mkQ (l a) from rfl, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change j a ∈ H0 V C ↔ _
    rw [hC]
    exact ⟨fun ⟨b,hb,h⟩ ↦ hj h ▸ hb, fun ha ↦ ⟨a,ha,rfl⟩⟩
  have h := (f.quotKerEquivOfSurjective sur).finrank_eq
  rw [hk] at h
  exact h.symm
end Linear

variable {X : ComplexVariety} (hX : X.IsNormal) (Y : BirationalModel X)

include hX in
/-- No extra H⁰ sections on the modification even for a non-effective divisor. -/
lemma base_sections (D : WeilDivisor Y.variety.scheme)
    (hp : ∀ E : PrimeDivisor Y.variety.scheme, Order.coheight (Y.morphism E.1) = 1 → D E ≤ 0)
    (u : Y.variety.scheme.functionFieldˣ) (hu : u ∈ divisorialSections Y.variety.scheme
      (rationalize Y.variety.scheme D)) :
    ∃ s : Γ(X.scheme, ⊤), Y.fieldEquiv (X.scheme.germToFunctionField ⊤ s) =
      (u : Y.variety.scheme.functionField) := by
  change ∃ s : Γ(X.scheme, ⊤), Y.fieldEquiv.toRingEquiv.toRingHom
    (X.scheme.germToFunctionField ⊤ s) = _
  rw [Y.induced]
  apply from_base hX Y
  intro E h
  have ho : 0 ≤ Y.variety.scheme.ord (u : Y.variety.scheme.functionField) E.1 + D E := by
    simpa [rationalize] using hu E
  exact le_trans ho (add_le_of_nonpos_right (hp E h))

variable {Z : Scheme.{0}} [IsIntegral Z] [IsNoetherian Z]
    (p : Z ⟶ Y.variety.scheme) [IsFinite p] [Etale p]

include hX in
/-- The same no-poles test on the finite cover is *not* tautological: the
images of potential pole divisors in X need not have codimension one. -/
lemma cover_sections (hZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (D : WeilDivisor Y.variety.scheme)
    (hp : ∀ E : PrimeDivisor Y.variety.scheme, Order.coheight (Y.morphism E.1) = 1 → D E ≤ 0)
    (u : Z.functionFieldˣ) (hu : u ∈ divisorialSections Z (rationalize Z (lift p D))) :
    ∃ s : Γ(Z, ⊤), Z.germToFunctionField ⊤ s = (u : Z.functionField) := by
  apply from_cover hX Y hZ p _ u.ne_zero
  intro F h
  have ho : 0 ≤ Z.ord (u : Z.functionField) F.1 + D (down p F) := by
    simpa [rationalize] using hu F
  exact le_trans ho (add_le_of_nonpos_right (hp (down p F) h))

include hX in
/-- The comparison on X uses the prescribed ℂ-action, not an abstract field isomorphism. -/
theorem rank_base (D C : WeilDivisor Y.variety.scheme)
    (hd : ∀ E : PrimeDivisor Y.variety.scheme, Order.coheight (Y.morphism E.1) = 1 → D E ≤ 0)
    (hc : ∀ E : PrimeDivisor Y.variety.scheme, Order.coheight (Y.morphism E.1) = 1 → C E ≤ 0)
    (I : Ideal Γ(X.scheme, ⊤)) (hbefore : ∀ s, passes D (Y.morphism.appTop s))
    (hat : ∀ s, passes C (Y.morphism.appTop s) ↔ s ∈ I) :
    letI := (scalars X).toAlgebra
    jumpRank Y.variety D C = Module.finrank ℂ (Γ(X.scheme, ⊤) ⧸ I) := by
  let := (scalars X).toAlgebra
  let k : Γ(X.scheme, ⊤) →ₐ[ℂ] X.scheme.functionField :=
    { (X.scheme.germToFunctionField ⊤).hom with commutes' := fun _ ↦ rfl }
  let j := Y.fieldEquiv.toLinearEquiv.toLinearMap.comp k.toLinearMap
  refine rank_comparison Y.variety Y.morphism.appTop.hom j
    (Y.fieldEquiv.injective.comp (X.scheme.germToFunctionField_injective _)) ?_ D C I
    (base_sections hX Y D hd) (base_sections hX Y C hc) hbefore hat
  intro s
  exact (DFunLike.congr_fun Y.induced _).trans (functionFieldPullback_germ Y.morphism ⊤ s)

/-- Give the cover the complex structure induced by its map to the affine base. -/
def overBase {Z : Scheme.{0}} [IsIntegral Z] (f : Z ⟶ X.scheme) [IsProper f] : ComplexVariety :=
  ⟨Z, f ≫ X.structural, inferInstance, inferInstance, inferInstance⟩

include hX in
/-- The rank upstairs uses the same scalar map as the Stein evaluation algebra. -/
theorem rank_cover (hZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (D C : WeilDivisor Y.variety.scheme)
    (hd : ∀ E : PrimeDivisor Y.variety.scheme, Order.coheight (Y.morphism E.1) = 1 → D E ≤ 0)
    (hc : ∀ E : PrimeDivisor Y.variety.scheme, Order.coheight (Y.morphism E.1) = 1 → C E ≤ 0)
    (J : Ideal Γ(Z, ⊤)) (hbefore : ∀ s, passes (lift p D) s)
    (hat : ∀ s, s ∈ J ↔ passes (lift p C) s) :
    letI := Y.proper
    let g := p ≫ Y.morphism
    letI := (g.appTop.hom.comp (scalars X)).toAlgebra
    jumpRank (overBase g) (lift p D) (lift p C) = Module.finrank ℂ (Γ(Z, ⊤) ⧸ J) := by
  have := Y.proper
  let g := p ≫ Y.morphism
  let := (g.appTop.hom.comp (scalars X)).toAlgebra
  let j : Γ(Z, ⊤) →ₐ[ℂ] (overBase g).scheme.functionField :=
    { (Z.germToFunctionField ⊤).hom with
      commutes' := by
        intro c
        change _ = Z.germToFunctionField ⊤ ((g ≫ X.structural).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c))
        rw [Scheme.Hom.comp_appTop]; rfl }
  exact rank_comparison (A := Γ(Z, ⊤)) (overBase g) (RingHom.id Γ(Z, ⊤)) j.toLinearMap
    (Z.germToFunctionField_injective _) (fun _ ↦ rfl) _ _ J
    (cover_sections hX Y p hZ D hd) (cover_sections hX Y p hZ C hc) hbefore (fun s ↦ (hat s).symm)

#print axioms sectionSpace_eq
#print axioms rank_comparison
#print axioms base_sections
#print axioms cover_sections
#print axioms rank_base
#print axioms rank_cover
end Q478.Vanish57
