import TestDiscrepancy56Differential

/-! The complex evaluation algebra of the reduced Stein fibre, with its dimension. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

variable {A B : Type} [CommRing A] [CommRing B]

lemma residue_base (a : ℂ →+* A) (ha : a.FiniteType) (m : Ideal A) [m.IsMaximal] :
    ((Ideal.Quotient.mk m).comp a).IsIntegral := by
  let := Ideal.Quotient.field m
  apply RingHom.Finite.to_isIntegral
  apply RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr
  exact (RingHom.FiniteType.of_surjective (Ideal.Quotient.mk m)
    Ideal.Quotient.mk_surjective).comp ha

lemma residue_above (a : ℂ →+* A) (ha : a.FiniteType) (f : A →+* B) (hf : f.IsIntegral)
    (q : Ideal B) [q.IsPrime] (hm : (q.comap f).IsMaximal) :
    Function.Bijective ((Ideal.Quotient.mk q).comp (f.comp a)) := by
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  have h := RingHom.IsIntegral.trans _ _ (residue_base a ha (q.comap f))
    (RingHom.IsIntegral.quotient f (I := q) hf)
  exact h

variable {X : ComplexVariety} [IsAffine X.scheme] {Z : Scheme.{0}}

def scalars (X : ComplexVariety) : ℂ →+* Γ(X.scheme, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.structural.appTop).hom

lemma scalars_ft : (scalars X).FiniteType := by
  refine (RingHom.finiteType_respectsIso.cancel_left_isIso
    (Scheme.ΓSpecIso (.of ℂ)).inv X.structural.appTop).mpr ?_
  rw [← X.structural.appLE_top]
  exact X.structural.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_top

lemma closed_maximal (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme)) :
    (X.scheme.toSpecΓ x).asIdeal.IsMaximal := by
  rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  simpa using X.scheme.toSpecΓ.isClosedMap _ hx

variable (g : Z ⟶ X.scheme) [IsProper g] (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))

include hx in
lemma branch_fields (b : branches g x) :
    Function.Bijective ((Ideal.Quotient.mk b.1.asIdeal).comp (g.appTop.hom.comp (scalars X))) := by
  apply residue_above _ scalars_ft _ (isIntegral_appTop_of_universallyClosed g)
  change (Spec.map g.appTop b.1).asIdeal.IsMaximal
  rw [show Spec.map g.appTop b.1 = X.scheme.toSpecΓ x from b.2]
  exact closed_maximal x hx

include hx in
lemma coprime_branches : Pairwise (fun b c : branches g x ↦ IsCoprime b.1.asIdeal c.1.asIdeal) := by
  have hm (b : branches g x) : b.1.asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    obtain ⟨b, hb⟩ := b
    rw [branches_eq] at hb
    obtain ⟨z, hz, rfl⟩ := hb
    exact closed_value g x hx z hz
  intro a b hab
  have := hm a
  have := hm b
  exact Ideal.isCoprime_of_isMaximal fun eq ↦ hab (Subtype.ext (PrimeSpectrum.ext eq))

include hx in
/-- Simultaneous complex evaluations on the branches, over the *same* evaluation of
base functions, and an actual global function separating them. -/
theorem evaluations [Finite (branches g x)] :
    ∃ (e : Γ(X.scheme, ⊤) →+* ℂ) (v : branches g x → Γ(Z, ⊤) →+* ℂ),
      (∀ b, (v b).comp g.appTop.hom = e) ∧ (∀ b s, s ∈ b.1.asIdeal ↔ v b s = 0) ∧
      ∃ t : Γ(Z, ⊤), Function.Injective (fun b ↦ v b t) := by
  classical
  let m := (X.scheme.toSpecΓ x).asIdeal
  have : m.IsMaximal := closed_maximal x hx
  let d := RingEquiv.ofBijective _ (IsAlgClosed.ringHom_bijective_of_isIntegral _
    (residue_base _ scalars_ft m))
  let r (b : branches g x) := RingEquiv.ofBijective _ (branch_fields g x hx b)
  let e := d.symm.toRingHom.comp (Ideal.Quotient.mk m)
  let v (b : branches g x) := (r b).symm.toRingHom.comp (Ideal.Quotient.mk b.1.asIdeal)
  have hk (b : branches g x) (s : Γ(Z, ⊤)) : s ∈ b.1.asIdeal ↔ v b s = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ((map_eq_zero_iff _ (r b).symm.injective)).symm
  refine ⟨e, v, ?_, hk, ?_⟩
  · intro b
    ext s
    have h : s - scalars X (e s) ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact (d.apply_symm_apply (Ideal.Quotient.mk m s)).symm
    have h' : g.appTop (s - scalars X (e s)) ∈ b.1.asIdeal := by
      change s - scalars X (e s) ∈ (Spec.map g.appTop b.1).asIdeal
      rw [show Spec.map g.appTop b.1 = X.scheme.toSpecΓ x from b.2]
      exact h
    rw [hk, map_sub, map_sub, sub_eq_zero] at h'
    exact h'.trans ((r b).symm_apply_apply (e s))
  · let := Fintype.ofFinite (branches g x)
    let := Fintype.toEncodable (branches g x)
    let a : branches g x ↪ ℂ := ⟨fun b ↦ (Encodable.encode b : ℂ),
      (Nat.cast_injective (R := ℂ)).comp Encodable.encode_injective⟩
    obtain ⟨t, ht⟩ := Ideal.pi_quotient_surjective (I := fun b : branches g x ↦ b.1.asIdeal)
      (coprime_branches g x hx) (fun b ↦ r b (a b))
    have hv (b : branches g x) : v b t = a b := by
      change (r b).symm (Ideal.Quotient.mk _ t) = _
      rw [ht b, RingEquiv.symm_apply_apply]
    exact ⟨t, by simp only [hv]; exact a.injective⟩

include hx in
/-- The actual reduced fibre has one complex dimension per branch, including when
proper global sections were only known to be integral over the base. -/
theorem branch_dimension [IsNoetherian Z] :
    letI := (g.appTop.hom.comp (scalars X)).toAlgebra
    Module.finrank ℂ (Γ(Z, ⊤) ⧸ ⨅ b : branches g x, b.1.asIdeal) = Nat.card (branches g x) := by
  classical
  let := (g.appTop.hom.comp (scalars X)).toAlgebra
  have hf : (branches g x).Finite := by rw [branches_eq]; exact finite_values g x hx
  let := hf.fintype
  let I := fun b : branches g x ↦ b.1.asIdeal
  let c : (Γ(Z, ⊤) ⧸ ⨅ b, I b) ≃ₐ[ℂ] ((b : branches g x) → Γ(Z, ⊤) ⧸ I b) :=
    { Ideal.quotientInfRingEquivPiQuotient I (coprime_branches g x hx) with
      commutes' := fun _ ↦ rfl }
  let d (b : branches g x) : ℂ ≃ₐ[ℂ] (Γ(Z, ⊤) ⧸ I b) :=
    { RingEquiv.ofBijective _ (branch_fields g x hx b) with commutes' := fun _ ↦ rfl }
  let a := c.trans (AlgEquiv.piCongrRight (fun b ↦ (d b).symm))
  rw [a.toLinearEquiv.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

#print axioms evaluations
#print axioms branch_dimension
end Q478.Discrepancy56
