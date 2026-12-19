import TestDiscrepancy56

/-! The Stein values seen over *each* point of a connected exceptional fibre. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {Z Y X : Scheme.{0}}

/-- Over a closed point the affinization takes values in closed points, even when the
scheme fibre is nonreduced. -/
lemma closed_value [IsAffine X] (g : Z ⟶ X) [IsProper g] (x : X)
    (hx : IsClosed ({x} : Set X)) (z : Z) (hz : g z = x) :
    IsClosed ({Z.toSpecΓ z} : Set (PrimeSpectrum Γ(Z, ⊤))) := by
  have hm : IsClosed ({X.toSpecΓ x} : Set (PrimeSpectrum Γ(X, ⊤))) := by
    simpa using X.toSpecΓ.isClosedMap _ hx
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hm ⊢
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap g.appTop.hom
    (isIntegral_appTop_of_universallyClosed g)
  change (Spec.map g.appTop (Z.toSpecΓ z)).asIdeal.IsMaximal
  rw [← Scheme.Hom.comp_apply, ← Scheme.toSpecΓ_naturality, Scheme.Hom.comp_apply, hz]
  exact hm

lemma finite_values [IsAffine X] [IsNoetherian Z] (g : Z ⟶ X) [IsProper g] (x : X)
    (hx : IsClosed ({x} : Set X)) : (Z.toSpecΓ '' (g ⁻¹' {x})).Finite := by
  classical
  obtain ⟨S, hs, hc, hi, h⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (hx.preimage g.continuous)
  let : Finite S := hs.to_subtype
  let q : S → PrimeSpectrum Γ(Z, ⊤) := fun s ↦ Z.toSpecΓ (hi s.1 s.2).genericPoint
  apply (finite_range q).subset
  rintro _ ⟨z, hz, rfl⟩
  rw [h] at hz
  obtain ⟨s, hs', hzs⟩ := mem_sUnion.mp hz
  have hg := (hi s hs').isGenericPoint_genericPoint (hc s hs')
  have he : (hi s hs').genericPoint ∈ g ⁻¹' {x} := by
    rw [h]
    exact mem_sUnion.mpr ⟨s, hs', hg.mem⟩
  have hv := closed_value g x hx _ he
  have hsp := (hg.specializes hzs).map Z.toSpecΓ.continuous
  exact ⟨⟨s, hs'⟩, (show Z.toSpecΓ z = _ from hv.stableUnderSpecialization hsp rfl).symm⟩

/-- The geometric set of primes of the affine Stein algebra over `x`. -/
def branches (g : Z ⟶ X) (x : X) : Set (PrimeSpectrum Γ(Z, ⊤)) :=
  Spec.map g.appTop ⁻¹' {X.toSpecΓ x}

lemma branches_eq [IsAffine X] (g : Z ⟶ X) [IsProper g] (x : X) :
    branches g x = Z.toSpecΓ '' (g ⁻¹' {x}) := by
  have : IsProper (Z.toSpecΓ ≫ Spec.map g.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    infer_instance
  have := IsProper.of_comp Z.toSpecΓ (Spec.map g.appTop)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have sur : Function.Surjective Z.toSpecΓ := by
    intro a
    have ha := Z.toSpecΓ.denseRange a
    rwa [Z.toSpecΓ.isClosedMap.isClosed_range.closure_eq] at ha
  ext a
  constructor
  · intro ha
    obtain ⟨z, rfl⟩ := sur a
    change Spec.map g.appTop (Z.toSpecΓ z) = X.toSpecΓ x at ha
    rw [← Scheme.Hom.comp_apply, ← Scheme.toSpecΓ_naturality, Scheme.Hom.comp_apply] at ha
    exact ⟨z, X.toSpecΓ.isOpenEmbedding.injective ha, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    change Spec.map g.appTop (Z.toSpecΓ z) = X.toSpecΓ x
    rw [← Scheme.Hom.comp_apply, ← Scheme.toSpecΓ_naturality, Scheme.Hom.comp_apply,
      show g z = x from hz]

/-- Being proper makes the Stein values closed; their finiteness makes them discrete on
this fibre. Openness and closedness of `p` propagate *each* value, not just their union. -/
theorem every_point [IsAffine X] [IsNoetherian Z]
    (f : Y ⟶ X) [IsProper f] (p : Z ⟶ Y) [IsFinite p] [Etale p]
    (x : X) (hx : IsClosed ({x} : Set X)) (hc : _root_.IsPreconnected (f ⁻¹' {x}))
    (y : Y) (hy : f y = x) : branches (p ≫ f) x = Z.toSpecΓ '' (p ⁻¹' {y}) := by
  let g := p ≫ f
  let V := g ⁻¹' {x}
  have hf := finite_values g x hx
  rw [branches_eq]
  apply Subset.antisymm _ (image_mono (by
    intro z hz
    exact (show f (p z) = x by rw [show p z = y from hz, hy])))
  rintro a ⟨z, hz, rfl⟩
  let a := Z.toSpecΓ z
  let T : Set (PrimeSpectrum Γ(Z, ⊤)) := Z.toSpecΓ '' V \ {a}
  have ht : IsClosed T := by
    rw [show T = ⋃ t ∈ T, ({t} : Set (PrimeSpectrum Γ(Z, ⊤))) by ext; simp]
    apply (hf.subset (show T ⊆ Z.toSpecΓ '' V from sdiff_subset)).isClosed_biUnion
    rintro _ ⟨⟨w, hw, rfl⟩, _⟩
    exact closed_value g x hx _ hw
  let U := Z.toSpecΓ ⁻¹' Tᶜ
  let W := Z.toSpecΓ ⁻¹' {a}
  have ho : IsOpen (p '' U) := p.isOpenMap _ (ht.isOpen_compl.preimage Z.toSpecΓ.continuous)
  have hcl : IsClosed (p '' W) := p.isClosedMap _
    ((closed_value g x hx z hz).preimage Z.toSpecΓ.continuous)
  have hsub : (f ⁻¹' {x}) ∩ (p '' U) ⊆ p '' W := by
    rintro _ ⟨hw, w, hwu, rfl⟩
    exact ⟨w, by_contra fun he ↦ hwu ⟨⟨w, hw, rfl⟩, he⟩, rfl⟩
  by_contra h
  have hny : y ∉ p '' W := by
    rintro ⟨w, hw, hw'⟩
    exact h ⟨w, hw', hw⟩
  have cov : f ⁻¹' {x} ⊆ p '' U ∪ (p '' W)ᶜ := by
    intro b _
    by_cases hb : b ∈ p '' W
    · obtain ⟨w, hw, rfl⟩ := hb
      exact Or.inl ⟨w, fun h' ↦ h'.2 hw, rfl⟩
    · exact Or.inr hb
  obtain ⟨w, hw, hw', hw''⟩ := hc _ _ ho hcl.isOpen_compl cov
    ⟨p z, hz, z, fun h' ↦ h'.2 rfl, rfl⟩ ⟨y, hy, hny⟩
  exact hw'' (hsub ⟨hw, hw'⟩)

/-- Chinese remainder evaluation on the reduced Stein fibre. -/
theorem branch_crt [IsAffine X] [IsNoetherian Z] (g : Z ⟶ X) [IsProper g]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    Nonempty ((Γ(Z, ⊤) ⧸ ⨅ b : branches g x, b.1.asIdeal) ≃+*
      ((b : branches g x) → Γ(Z, ⊤) ⧸ b.1.asIdeal)) := by
  have hf : (branches g x).Finite := by rw [branches_eq]; exact finite_values g x hx
  have := hf.to_subtype
  have hm (b : branches g x) : b.1.asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    obtain ⟨b, hb⟩ := b
    rw [branches_eq] at hb
    obtain ⟨z, hz, rfl⟩ := hb
    exact closed_value g x hx z hz
  refine ⟨Ideal.quotientInfRingEquivPiQuotient (fun b : branches g x ↦ b.1.asIdeal) ?_⟩
  intro a b hab
  have := hm a
  have := hm b
  exact Ideal.isCoprime_of_isMaximal fun eq ↦ hab (Subtype.ext (PrimeSpectrum.ext eq))

#print axioms every_point
#print axioms branch_crt
end Q478.Discrepancy56
