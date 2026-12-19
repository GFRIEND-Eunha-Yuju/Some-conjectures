import WholeAtlasAction

/-! # Restricting an invariant morphism to an open of its target (Proposition 4.2)

The inverse image is viewed as an open of the original scheme. Saturation is
checked on the common open of the arrow scheme, and invariance on arbitrary
scheme-valued tests, without any reducedness or groupoid hypothesis. -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole.AtlasAction
noncomputable section

variable {S B X Y : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}

section Restriction
variable (L : X.Opens) (g : L.toScheme ⟶ Y) (W : Y.Opens)

/-- The inverse image in `L`, regarded as an open of `X`. -/
def targetOpen : X.Opens := L.ι ''ᵁ (g ⁻¹ᵁ W)

theorem targetOpen_le : targetOpen L g W ≤ L := L.ι_image_le _

@[simp] theorem preimage_targetOpen : L.ι ⁻¹ᵁ targetOpen L g W = g ⁻¹ᵁ W :=
  L.ι.preimage_image_eq _

/-- The actual restriction to `W`, with source an open subscheme of `X`. -/
def restrictTarget : (targetOpen L g W).toScheme ⟶ W.toScheme :=
  (L.ι.isoImage (g ⁻¹ᵁ W)).inv ≫ (g ∣_ W)

theorem isPullback_restrictTarget :
    IsPullback (restrictTarget L g W) (X.homOfLE (targetOpen_le L g W)) W.ι g := by
  have sq : IsPullback (L.ι.isoImage (g ⁻¹ᵁ W)).inv (X.homOfLE (targetOpen_le L g W))
      (g ⁻¹ᵁ W).ι (𝟙 L.toScheme) := by
    apply IsPullback.of_horiz_isIso
    exact ⟨by rw [Category.comp_id]; exact L.isoImage_ι_inv_ι _⟩
  simpa only [Category.id_comp, restrictTarget, targetOpen] using
    sq.paste_horiz (isPullback_morphismRestrict g W)

@[reassoc] theorem restrictTarget_ι :
    restrictTarget L g W ≫ W.ι = X.homOfLE (targetOpen_le L g W) ≫ g :=
  (isPullback_restrictTarget L g W).w

theorem isDominant_restrictTarget [hg : IsDominant g] : IsDominant (restrictTarget L g W) := by
  have : IsDominant (g ∣_ W) := IsZariskiLocalAtTarget.restrict (P := @IsDominant) hg W
  exact (IsDominant.comp_iff (L.ι.isoImage (g ⁻¹ᵁ W)).inv (g ∣_ W)).mpr this

theorem targetOpen_nonempty [IsDominant g] (hW : (W : Set Y).Nonempty) :
    (targetOpen L g W : Set X).Nonempty := by
  obtain ⟨x, hx⟩ := g.denseRange.exists_mem_open W.isOpen hW
  exact ⟨L.ι x, x, hx, rfl⟩

end Restriction

variable (A : AtlasAction D a π)

/-- On the open of arrows lying over `L` both endpoints lift to `L` and have
identical composites with `g`. Thus their inverse images of `W` agree. -/
theorem saturated_targetOpen (L : X.Opens) (hs : A.Saturated L) (g : L.toScheme ⟶ Y)
    (hg : A.Invariant L g) (W : Y.Opens) : A.Saturated (targetOpen L g W) := by
  let u := pullback.snd D.t a
  let T := u ⁻¹ᵁ L
  have hT : A.act ⁻¹ᵁ L = T := hs
  let x := u ∣_ L
  let y := A.act.resLE L T hT.ge
  have hx : x ≫ L.ι = T.ι ≫ u := morphismRestrict_ι u L
  have hy : y ≫ L.ι = T.ι ≫ A.act := A.act.resLE_comp_ι hT.ge
  have hc : Carries A.act (T.ι ≫ pullback.fst D.t a) (x ≫ L.ι) (y ≫ L.ι) := by
    rw [hx, hy]
    exact A.pre (r := pullback.fst D.t a) (x := u) (y := A.act)
      ⟨pullback.condition, by simp [u]⟩ T.ι
  have eq : T.ι ⁻¹ᵁ A.act ⁻¹ᵁ targetOpen L g W = T.ι ⁻¹ᵁ u ⁻¹ᵁ targetOpen L g W := by
    rw [← Scheme.Hom.comp_preimage T.ι A.act, ← hy, ← Scheme.Hom.comp_preimage T.ι u, ← hx,
      Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, preimage_targetOpen,
      ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hg hc]
  have hs' : A.act ⁻¹ᵁ targetOpen L g W ≤ T :=
    (A.act.preimage_mono (targetOpen_le L g W)).trans_eq hT
  have ht' : u ⁻¹ᵁ targetOpen L g W ≤ T := u.preimage_mono (targetOpen_le L g W)
  unfold Saturated
  simpa only [Scheme.Hom.image_preimage_eq_opensRange_inf, T.opensRange_ι,
    inf_eq_right.mpr hs', inf_eq_right.mpr ht'] using congrArg (T.ι ''ᵁ ·) eq

/-- An arrow on the smaller open is also an arrow on `L`; cancel the open
immersion `W.ι` after applying the original invariance. -/
theorem invariant_restrictTarget (L : X.Opens) (g : L.toScheme ⟶ Y) (hg : A.Invariant L g)
    (W : Y.Opens) : A.Invariant (targetOpen L g W) (restrictTarget L g W) := by
  intro P r x y h
  let i := X.homOfLE (targetOpen_le L g W)
  have hc : Carries A.act r ((x ≫ i) ≫ L.ι) ((y ≫ i) ≫ L.ι) := by
    simpa only [i, Category.assoc, Scheme.homOfLE_ι] using h
  rw [← cancel_mono W.ι, Category.assoc, Category.assoc, restrictTarget_ι]
  simpa only [Category.assoc] using hg hc

end
end Positive.Whole.AtlasAction

#print axioms Positive.Whole.AtlasAction.saturated_targetOpen

#print axioms Positive.Whole.AtlasAction.invariant_restrictTarget

#print axioms Positive.Whole.AtlasAction.isDominant_restrictTarget
