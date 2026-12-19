import WholeCoverSaturation

/-! # Transporting a patch into an equivariant open enlargement

An arrow starting in the image lifts by the action on the smaller scheme.
We use the inverse arrow only for the reverse inclusion in saturation.
The map on the image is transported by the open-image isomorphism, not
extended to the complement. -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole.AtlasAction
noncomputable section

variable {S B X V Y P : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {b : V ⟶ D.U}
  {π : X ⟶ B} {ρ : V ⟶ B} {A : AtlasAction D a π} {C : AtlasAction D b ρ}
  {i : X ⟶ V} {r : P ⟶ D.R}

/-- An input lift determines an output lift on the same test scheme. -/
theorem Equivariant.lift_carries (hi : A.Equivariant C i) {x : P ⟶ X} {y : P ⟶ V}
    (h : Carries C.act r (x ≫ i) y) :
    ∃ z : P ⟶ X, Carries A.act r x z ∧ z ≫ i = y := by
  have e : r ≫ D.t = x ≫ a := by
    rw [← hi.anchor, ← Category.assoc]
    exact (C.ends h).1
  have hz : Carries A.act r x (pullback.lift r x e ≫ A.act) := ⟨e, rfl⟩
  exact ⟨_, hz, C.unique (hi hz) h⟩

/-- A monic equivariant map reflects the action on all scheme-valued tests. -/
theorem Equivariant.carries_iff [Mono i] (hi : A.Equivariant C i) {x y : P ⟶ X} :
    Carries C.act r (x ≫ i) (y ≫ i) ↔ Carries A.act r x y := by
  refine ⟨?_, fun h => hi h⟩
  intro h
  obtain ⟨z, hz, e⟩ := hi.lift_carries h
  rwa [← (cancel_mono i).mp e]

variable [IsOpenImmersion i] {H : X.Opens} {g : H.toScheme ⟶ Y} {τ : Y ⟶ B}

/-- Restrict the test to where its input lies in the open image, then lift
that input through the image isomorphism. This direction needs no inverses. -/
theorem Equivariant.preimage_image_le (hi : A.Equivariant C i) (hH : A.Saturated H)
    {x y : P ⟶ V} (h : Carries C.act r x y) :
    x ⁻¹ᵁ (i ''ᵁ H) ≤ y ⁻¹ᵁ (i ''ᵁ H) := by
  let T := x ⁻¹ᵁ (i ''ᵁ H)
  let u := (x ∣_ (i ''ᵁ H)) ≫ (i.isoImage H).inv
  have hx : (u ≫ H.ι) ≫ i = T.ι ≫ x := by
    simp only [u, Category.assoc, Scheme.Hom.isoImage_inv_ι]
    exact morphismRestrict_ι x _
  have hc := C.pre h T.ι
  rw [← hx] at hc
  obtain ⟨v, hv, hy⟩ := hi.lift_carries hc
  have ht : T.ι ⁻¹ᵁ (y ⁻¹ᵁ (i ''ᵁ H)) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, ← hy, Scheme.Hom.comp_preimage, i.preimage_image_eq,
      hH.preimage_eq hv, Scheme.Hom.comp_preimage, H.ι_preimage_self, Scheme.Hom.preimage_top]
  simpa only [ht, T.ι_image_top] using T.ι.image_preimage_le (y ⁻¹ᵁ (i ''ᵁ H))

/-- Use the inverse of the universal arrow for the other inclusion. -/
theorem Equivariant.saturated_image [GroupoidLaws D] (hi : A.Equivariant C i)
    (hH : A.Saturated H) : C.Saturated (i ''ᵁ H) := by
  have h : Carries C.act (pullback.fst D.t b) (pullback.snd D.t b) C.act :=
    ⟨pullback.condition, by rw [pullback.lift_fst_snd, Category.id_comp]⟩
  exact le_antisymm (hi.preimage_image_le hH (C.reverse h)) (hi.preimage_image_le hH h)

/-- The map on the open image, with its original target. -/
def openImageMap (i : X ⟶ V) [IsOpenImmersion i] (H : X.Opens) (g : H.toScheme ⟶ Y) :
    (i ''ᵁ H).toScheme ⟶ Y := (i.isoImage H).inv ≫ g

@[reassoc (attr := simp)] theorem isoImage_hom_openImageMap :
    (i.isoImage H).hom ≫ openImageMap i H g = g := by
  simp only [openImageMap, Iso.hom_inv_id_assoc]

/-- No saturation or inverse-arrow law is needed for invariance on the image. -/
theorem Equivariant.invariant_image (hi : A.Equivariant C i) (hg : A.Invariant H g) :
    C.Invariant (i ''ᵁ H) (openImageMap i H g) := by
  intro P r x y h
  have hc : Carries A.act r ((x ≫ (i.isoImage H).inv) ≫ H.ι)
      ((y ≫ (i.isoImage H).inv) ≫ H.ι) := by
    apply hi.carries_iff.mp
    simpa only [Category.assoc, Scheme.Hom.isoImage_inv_ι] using h
  simpa only [openImageMap, Category.assoc] using hg hc

theorem isDominant_openImageMap [hg : IsDominant g] : IsDominant (openImageMap i H g) :=
  (IsDominant.comp_iff (i.isoImage H).inv g).mpr hg

@[reassoc] theorem openImageMap_over (hi : i ≫ ρ = π) (hg : g ≫ τ = H.ι ≫ π) :
    openImageMap i H g ≫ τ = (i ''ᵁ H).ι ≫ ρ := by
  rw [openImageMap, Category.assoc, hg, ← hi, i.isoImage_inv_ι_assoc]

/-- Transport all patch data together when enlarging the cover over `B`. -/
theorem Equivariant.open_image [GroupoidLaws D] (hi : A.Equivariant C i) (ei : i ≫ ρ = π)
    (hH : A.Saturated H) [IsDominant g] (hg : A.Invariant H g) (eg : g ≫ τ = H.ι ≫ π) :
    C.Saturated (i ''ᵁ H) ∧ IsDominant (openImageMap i H g) ∧
      C.Invariant (i ''ᵁ H) (openImageMap i H g) ∧ openImageMap i H g ≫ τ = (i ''ᵁ H).ι ≫ ρ :=
  ⟨hi.saturated_image hH, isDominant_openImageMap, hi.invariant_image hg, openImageMap_over ei eg⟩

#print axioms Equivariant.saturated_image
#print axioms Equivariant.invariant_image
#print axioms isDominant_openImageMap
#print axioms openImageMap_over
#print axioms Equivariant.open_image

end
end Positive.Whole.AtlasAction
