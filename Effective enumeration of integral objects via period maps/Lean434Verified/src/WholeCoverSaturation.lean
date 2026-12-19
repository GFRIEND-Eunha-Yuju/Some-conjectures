import WholeAtlasAction

/-! # Saturated opens under equivariant covers

Equivariance preserves saturation by inverse image. For descent, pull the
arrow scheme back along the surjection; no section of the cover is needed.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole.AtlasAction

variable {S B X X₁ X₂ : Scheme.{0}} {D : Atlas S}
  {a : X ⟶ D.U} {π : X ⟶ B} {A : AtlasAction D a π}

private theorem carries_act (A : AtlasAction D a π) :
    Carries A.act (pullback.fst D.t a) (pullback.snd D.t a) A.act :=
  ⟨pullback.condition, by rw [pullback.lift_fst_snd, Category.id_comp]⟩

/-- The two ends of any action on a test scheme pull back a saturated open equally. -/
theorem Saturated.preimage_eq {L : X.Opens} (hL : A.Saturated L)
    {P : Scheme.{0}} {r : P ⟶ D.R} {x y : P ⟶ X} (h : Carries A.act r x y) :
    y ⁻¹ᵁ L = x ⁻¹ᵁ L := by
  obtain ⟨e, rfl⟩ := h
  unfold Saturated at hL
  rw [Scheme.Hom.comp_preimage, hL, ← Scheme.Hom.comp_preimage, pullback.lift_snd]

/-- Saturated opens are closed under binary intersection. -/
theorem Saturated.inf {L M : X.Opens} (hL : A.Saturated L) (hM : A.Saturated M) :
    A.Saturated (L ⊓ M) := by
  unfold Saturated at hL hM ⊢
  rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf, hL, hM]

variable {a₁ : X₁ ⟶ D.U} {a₂ : X₂ ⟶ D.U} {π₁ : X₁ ⟶ B} {π₂ : X₂ ⟶ B}
  {A₁ : AtlasAction D a₁ π₁} {A₂ : AtlasAction D a₂ π₂} {q : X₂ ⟶ X₁}
  {O : X₁.Opens} {L : X₂.Opens}

/-- Applying equivariance to the unit recovers compatibility with the anchors. -/
theorem Equivariant.anchor (hq : A₂.Equivariant A₁ q) : q ≫ a₁ = a₂ := by
  have h := A₂.unit (𝟙 X₂)
  simpa only [Category.id_comp] using (A₁.ends (hq h)).1.symm.trans (A₂.ends h).1

/-- No surjectivity is required for pullback. -/
theorem Equivariant.saturated_preimage (hq : A₂.Equivariant A₁ q) (hO : A₁.Saturated O) :
    A₂.Saturated (q ⁻¹ᵁ O) :=
  hO.preimage_eq (hq (carries_act A₂))

/-- Intersect a saturated open upstairs with one pulled back from downstairs. -/
theorem Equivariant.saturated_inf_preimage (hq : A₂.Equivariant A₁ q)
    (hL : A₂.Saturated L) (hO : A₁.Saturated O) : A₂.Saturated (L ⊓ q ⁻¹ᵁ O) :=
  hL.inf (hq.saturated_preimage hO)

/-- Saturation of a given open can be checked after a surjective equivariant pullback. -/
theorem Equivariant.saturated_of_preimage (hq : A₂.Equivariant A₁ q) [Surjective q]
    (hO : A₂.Saturated (q ⁻¹ᵁ O)) : A₁.Saturated O := by
  -- On this base change of the arrow scheme the input of the action lifts to X₂.
  let x := pullback.fst q (pullback.snd D.t a₁)
  let v := pullback.snd q (pullback.snd D.t a₁)
  let r := v ≫ pullback.fst D.t a₁
  have hx : x ≫ q = v ≫ pullback.snd D.t a₁ := pullback.condition
  have e : r ≫ D.t = x ≫ a₂ := by
    unfold r
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← hx, Category.assoc, hq.anchor]
  let y := pullback.lift r x e ≫ A₂.act
  have h : Carries A₂.act r x y := ⟨e, rfl⟩
  have hy : y ≫ q = v ≫ A₁.act := by
    have hc := hq h
    rw [hx] at hc
    exact A₁.unique hc (A₁.pre (carries_act A₁) v)
  have he : (v ≫ A₁.act) ⁻¹ᵁ O = (v ≫ pullback.snd D.t a₁) ⁻¹ᵁ O := by
    rw [← hy, ← hx]
    exact hO.preimage_eq h
  -- Surjectivity survives base change, so equality of opens descends along v.
  unfold Saturated
  apply SetLike.ext
  intro z
  obtain ⟨w, rfl⟩ := v.surjective z
  exact SetLike.ext_iff.mp he w

theorem Equivariant.saturated_preimage_iff (hq : A₂.Equivariant A₁ q) [Surjective q]
    (O : X₁.Opens) : A₂.Saturated (q ⁻¹ᵁ O) ↔ A₁.Saturated O :=
  ⟨hq.saturated_of_preimage, hq.saturated_preimage⟩

/-- The same test applies to the intersection, without assuming either factor saturated. -/
theorem Equivariant.saturated_preimage_inf_iff (hq : A₂.Equivariant A₁ q) [Surjective q]
    (O P : X₁.Opens) : A₂.Saturated (q ⁻¹ᵁ O ⊓ q ⁻¹ᵁ P) ↔ A₁.Saturated (O ⊓ P) :=
  hq.saturated_preimage_iff (O ⊓ P)

end Positive.Whole.AtlasAction

#print axioms Positive.Whole.AtlasAction.Equivariant.saturated_preimage_iff
