import WholeSpreadOpen

/-! # Spreading a range constraint and transporting a map to an open image

Only the source of the range constraint is required to be a good tower.
In particular the fixed target, its open and the maps to it need not be qc. -/

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence.Spread

namespace Positive.Whole.OpenSpread
noncomputable section
universe u

section Tower
variable {I : Type u} [Preorder I] [OrderTop I] [Stages I] {X : Tower I} [X.Good]
  {N₀ : Scheme.{u}} {r : ∀ i, X.obj i ⟶ N₀}

/-- Use only `⊤ ≤ U i`, so compactness is needed for the whole source, not `U i`. -/
theorem eventually_eq_top {U : ∀ i, (X.obj i).Opens} (hU : X.OpenFamily U)
    (h : U ⊤ = ⊤) : ∀ᶠ i in stages I, U i = ⊤ := by
  have ht : X.OpenFamily (fun _ ↦ ⊤) := fun _ _ _ ↦ rfl
  exact (eventually_le ht hU (fun _ ↦ isCompact_univ) h.ge).mono fun _ hi ↦ eq_top_iff.mpr hi

/-- A natural map landing in `R` at the apex lands in `R` on a tail. -/
theorem eventually_preimage_eq_top (hr : X.Natural (Tower.const I N₀) r)
    (R : N₀.Opens) (h : r ⊤ ⁻¹ᵁ R = ⊤) : ∀ᶠ i in stages I, r i ⁻¹ᵁ R = ⊤ :=
  eventually_eq_top (const_preimage hr R) h

end Tower

/-- Apply after choosing a factorization at a single stage. -/
theorem image_top_le_of_preimage_eq_top {X V N N₀ : Scheme.{u}} {r : X ⟶ N₀}
    {R : N₀.Opens} (h : r ⁻¹ᵁ R = ⊤) (j : X ⟶ V) [IsOpenImmersion j]
    (q : V ⟶ N) (t : N ⟶ N₀) (e : r = j ≫ q ≫ t) :
    j ''ᵁ ⊤ ≤ q ⁻¹ᵁ (t ⁻¹ᵁ R) := by
  rw [e, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage] at h
  rw [← h]
  exact j.image_preimage_le _

/-- Only the composites must be natural. The intermediate schemes and factors
can vary arbitrarily with the index. -/
theorem eventually_image_top_le {I : Type u} [Preorder I] [OrderTop I] [Stages I]
    {X : Tower I} [X.Good] {N₀ : Scheme.{u}} {r : ∀ i, X.obj i ⟶ N₀}
    (hr : X.Natural (Tower.const I N₀) r) (R : N₀.Opens) (h : r ⊤ ⁻¹ᵁ R = ⊤)
    {V N : I → Scheme.{u}} (j : ∀ i, X.obj i ⟶ V i) [∀ i, IsOpenImmersion (j i)]
    (q : ∀ i, V i ⟶ N i) (t : ∀ i, N i ⟶ N₀) (e : ∀ i, r i = j i ≫ q i ≫ t i) :
    ∀ᶠ i in stages I, j i ''ᵁ ⊤ ≤ q i ⁻¹ᵁ (t i ⁻¹ᵁ R) :=
  (eventually_preimage_eq_top hr R h).mono fun i hi ↦
    image_top_le_of_preimage_eq_top hi (j i) (q i) (t i) (e i)

section Image
variable {X V Y : Scheme.{u}} (j : X ⟶ V) [IsOpenImmersion j]

/-- Transport of a map defined on an arbitrary open of the source. -/
theorem isDominant_isoImage_inv_comp (H : X.Opens) (g : H.toScheme ⟶ Y) [IsDominant g] :
    IsDominant ((j.isoImage H).inv ≫ g) :=
  (IsDominant.comp_iff (j.isoImage H).inv g).mpr inferInstance

theorem range_isoImage_inv_comp (H : X.Opens) (g : H.toScheme ⟶ Y) :
    Set.range ((j.isoImage H).inv ≫ g) = Set.range g :=
  (j.isoImage H).inv.surjective.range_comp g

/-- For `g` on `X` itself, include the canonical map from the top open. -/
theorem isDominant_isoImage_top_inv_comp (g : X ⟶ Y) [IsDominant g] :
    IsDominant ((j.isoImage ⊤).inv ≫ (⊤ : X.Opens).ι ≫ g) := by
  have : IsDominant (X.topIso.hom ≫ g) := (IsDominant.comp_iff _ g).mpr inferInstance
  exact isDominant_isoImage_inv_comp j ⊤ (X.topIso.hom ≫ g)

/-- Equality of the actual point-set ranges, without assuming dominance. -/
theorem range_isoImage_top_inv_comp (g : X ⟶ Y) :
    Set.range ((j.isoImage ⊤).inv ≫ (⊤ : X.Opens).ι ≫ g) = Set.range g :=
  (range_isoImage_inv_comp j ⊤ (X.topIso.hom ≫ g)).trans (X.topIso.hom.surjective.range_comp g)

end Image

#print axioms eventually_eq_top
#print axioms eventually_preimage_eq_top
#print axioms image_top_le_of_preimage_eq_top
#print axioms eventually_image_top_le
#print axioms isDominant_isoImage_inv_comp
#print axioms range_isoImage_inv_comp
#print axioms isDominant_isoImage_top_inv_comp
#print axioms range_isoImage_top_inv_comp
end
end Positive.Whole.OpenSpread
