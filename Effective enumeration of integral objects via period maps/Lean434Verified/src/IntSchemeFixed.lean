import IntAffineFixed
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Etale

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace Q478.External

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem int_scheme_fixed_of_affine {L F : Type} [Field L] [Field F]
    (j : F →+* L) {ι : Type} (g : ι → L →+* L)
    (desc : ∀ (A : CommRingCat.{0}) (φ : A →+* L),
      (∀ t a, g t (φ a) = φ a) → ∃ ψ : A →+* F, ∀ a, j (ψ a) = φ a)
    {X : Scheme.{0}} (x : Spec (CommRingCat.of L) ⟶ X)
    (hx : ∀ t, Spec.map (CommRingCat.ofHom (g t)) ≫ x = x) :
    ∃ y : Spec (CommRingCat.of F) ⟶ X, Spec.map (CommRingCat.ofHom j) ≫ y = x := by
  obtain ⟨A, i, hi, hy, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := x (IsLocalRing.closedPoint L)) (U := ⊤) (by simp)
  have hr : Set.range x ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map x.continuous).mem_open
      i.opensRange.2 hy
  let u := IsOpenImmersion.lift i x hr
  have hu : u ≫ i = x := IsOpenImmersion.lift_fac i x hr
  let φ := Spec.preimage u
  have hφ : Spec.map φ = u := Spec.map_preimage _
  have hfix (t : ι) : φ ≫ CommRingCat.ofHom (g t) = φ := by
    have he : Spec.map (φ ≫ CommRingCat.ofHom (g t)) = Spec.map φ := by
      apply (cancel_mono i).mp
      rw [Spec.map_comp, hφ, Category.assoc, hu, hx]
    exact congrArg Quiver.Hom.unop (Scheme.Spec.map_injective he)
  obtain ⟨ψ, hψ⟩ := desc A φ.hom (fun t a => congrArg (fun f => f.hom a) (hfix t))
  have he : (CommRingCat.ofHom ψ : A ⟶ CommRingCat.of F) ≫ CommRingCat.ofHom j = φ := by
    ext a
    exact hψ a
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ i, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp, he, hφ, hu]

theorem int_scheme_fixed (M : IntermediateField ℚ ℂ) [NumberField M]
    {X : Scheme.{0}} (x : Spec (CommRingCat.of qbar) ⟶ X)
    (hx : ∀ σ : GQ, σ ∈ GK M → Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x = x) :
    ∃ y : Spec (CommRingCat.of M) ⟶ X,
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom) ≫ y = x := by
  refine int_scheme_fixed_of_affine _ (fun σ : GK M => σ.val.toRingHom) ?_ x
    (fun σ => hx σ.val σ.property)
  intro A φ h
  obtain ⟨ψ, hψ, _⟩ := (affine_fixed_iff M φ).mp h
  exact ⟨ψ, fun a => Subtype.ext (hψ a)⟩

theorem int_field_epi {F L : Type} [Field F] [Field L] (j : F →+* L) :
    Epi (Spec.map (CommRingCat.ofHom j)) := by
  haveI : Surjective (Spec.map (CommRingCat.ofHom j)) :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem int_scheme_fixed_unique (M : IntermediateField ℚ ℂ) [NumberField M]
    {X : Scheme.{0}} (x : Spec (CommRingCat.of qbar) ⟶ X)
    (hx : ∀ σ : GQ, σ ∈ GK M → Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x = x) :
    ∃! y : Spec (CommRingCat.of M) ⟶ X,
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom) ≫ y = x := by
  obtain ⟨y, hy⟩ := int_scheme_fixed M x hx
  let j := (IntermediateField.inclusion (nf_le_qbar M)).toRingHom
  haveI := int_field_epi j
  exact ⟨y, hy, fun _ hz => (cancel_epi (Spec.map (CommRingCat.ofHom j))).mp (hz.trans hy.symm)⟩

#print axioms int_field_epi
#print axioms int_scheme_fixed_unique
#print axioms int_scheme_fixed_of_affine
#print axioms int_scheme_fixed
end Q478.External
