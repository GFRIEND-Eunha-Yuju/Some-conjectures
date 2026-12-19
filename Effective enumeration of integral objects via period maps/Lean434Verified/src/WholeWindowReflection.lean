import WholeOpenImage
import WholeNormalModification

/-! # Reflecting an invariant window through a field extension

For a given model, equality on a test scheme can be checked after pulling
back the object projection along the input of the arrow. This projection
is faithfully flat even when the test is nonreduced. No geometric points,
sections of the extension, or inverse arrows are needed. -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole

variable {S X X' Y Y' : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {a' : X' ⟶ D.U}
  {q : X' ⟶ X} {v : Y' ⟶ Y} {H : X.Opens} {g : H.toScheme ⟶ Y}
  {g' : (q ⁻¹ᵁ H).toScheme ⟶ Y'}

namespace AtlasAction
section Projection
variable {B B' : Scheme.{0}} {π : X ⟶ B} {ρ : X' ⟶ B} {π' : X' ⟶ B'}
  {A : AtlasAction D a π} {C : AtlasAction D a' ρ}

/-- View the same action over the smaller field. Its graph, saturation and
invariance are definitionally unchanged. -/
def postBase (E : AtlasAction D a' π') (b : B' ⟶ B) : AtlasAction D a' (π' ≫ b) where
  act := E.act
  source := E.source
  «over» := by rw [← Category.assoc, E.over, Category.assoc]
  unit := E.unit
  cocycle := E.cocycle

/-- Invariance of the composite with the restricted projection is equivalent
upstairs and downstairs. Neither open needs to be assumed saturated. -/
theorem Equivariant.invariant_preimage_iff (hq : C.Equivariant A q) [Flat q] [Surjective q]
    (H : X.Opens) (g : H.toScheme ⟶ Y) :
    C.Invariant (q ⁻¹ᵁ H) ((q ∣_ H) ≫ g) ↔ A.Invariant H g := by
  constructor
  · intro hg P r x y h
    let u := pullback.fst q (x ≫ H.ι)
    let p := pullback.snd q (x ≫ H.ι)
    have hx : u ≫ q = p ≫ x ≫ H.ι := pullback.condition
    have hc := A.pre h p
    rw [← hx] at hc
    obtain ⟨w, hw, hy⟩ := hq.lift_carries hc
    -- Both endpoints actually factor through the inverse image of H.
    have sx : (p ≫ x) ≫ H.ι = u ≫ q := by rw [Category.assoc, hx]
    have sy : (p ≫ y) ≫ H.ι = w ≫ q := by rw [Category.assoc, hy]
    have sq := isPullback_morphismRestrict q H
    have hl : Carries C.act (p ≫ r) (sq.lift _ _ sx ≫ (q ⁻¹ᵁ H).ι)
        (sq.lift _ _ sy ≫ (q ⁻¹ᵁ H).ι) := by
      rw [sq.lift_snd, sq.lift_snd]
      exact hw
    have : Epi p := Flat.epi_of_flat_of_surjective p
    apply (cancel_epi p).mp
    simpa only [← Category.assoc, sq.lift_fst] using hg hl
  · intro hg P r x y h
    have hc : Carries A.act r ((x ≫ (q ∣_ H)) ≫ H.ι) ((y ≫ (q ∣_ H)) ≫ H.ι) := by
      simpa only [Category.assoc, morphismRestrict_ι] using hq h
    simpa only [Category.assoc] using hg hc

/-- For reflection, only commutativity is needed on the target side. -/
theorem Equivariant.invariant_of_comparison (hq : C.Equivariant A q) [Flat q] [Surjective q]
    (e : (q ∣_ H) ≫ g = g' ≫ v) (hg' : C.Invariant (q ⁻¹ᵁ H) g') : A.Invariant H g := by
  apply (hq.invariant_preimage_iff H g).mp
  rw [e]
  intro P r x y h
  rw [← Category.assoc, hg' h, Category.assoc]

end Projection
end AtlasAction

variable {K L : Type} [Field K] [Field L] {i : K →+* L}
  {π : X ⟶ Sp K} {π' : X' ⟶ Sp L} {A : AtlasAction D a π} {C : AtlasAction D a' π'}

private theorem field_projection_flat_surjective (sq : IsPullback q π' π (Sp.map i)) :
    Flat q ∧ Surjective q := by
  obtain ⟨_, hs, hf⟩ := field_fpqc i
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) sq.flip hf,
    MorphismProperty.of_isPullback (P := @Surjective) sq.flip hs⟩

/-- Saturation is detected on the given scalar extension of the object scheme. -/
theorem AtlasAction.saturated_iff_of_field (sq : IsPullback q π' π (Sp.map i))
    (hq : (C.postBase (Sp.map i)).Equivariant A q) (H : X.Opens) :
    C.Saturated (q ⁻¹ᵁ H) ↔ A.Saturated H := by
  have := (field_projection_flat_surjective sq).2
  exact hq.saturated_preimage_iff H

/-- The upper target may be any scheme mapping to the lower target. In
particular `e` can be the commutativity of a cartesian comparison of maps. -/
theorem AtlasAction.invariant_of_field (sq : IsPullback q π' π (Sp.map i))
    (hq : (C.postBase (Sp.map i)).Equivariant A q)
    (e : (q ∣_ H) ≫ g = g' ≫ v) (hg' : C.Invariant (q ⁻¹ᵁ H) g') : A.Invariant H g := by
  obtain ⟨_, _⟩ := field_projection_flat_surjective sq
  exact hq.invariant_of_comparison e hg'

namespace NormalModification
attribute [local instance] NormalModification.qc
variable (M : NormalModification A)
variable {u : X' ⟶ M.O.ι.normalization} {R : M.O.ι.normalization.Opens}
  {f : R.toScheme ⟶ Y}
  {f' : (u ⁻¹ᵁ R).toScheme ⟶ Y'}

/-- Reflect the two action conditions of a window on the normalization.
The comparison uses the actual `M.action`, not an action chosen after extension. -/
theorem reflect_window (sq : IsPullback u π' (M.O.ι.fromNormalization ≫ π) (Sp.map i))
    (hu : (C.postBase (Sp.map i)).Equivariant M.action u)
    (e : (u ∣_ R) ≫ f = f' ≫ v) (hs : C.Saturated (u ⁻¹ᵁ R))
    (hf : C.Invariant (u ⁻¹ᵁ R) f') : M.action.Saturated R ∧ M.action.Invariant R f :=
  ⟨(AtlasAction.saturated_iff_of_field sq hu R).mp hs, AtlasAction.invariant_of_field sq hu e hf⟩

/-- With a cartesian target too, the ontoness and base equation required
for a window also descend. The comparison of the maps only has to commute. -/
theorem reflect_window_over {τ : Y ⟶ Sp K} {τ' : Y' ⟶ Sp L}
    (sq : IsPullback u π' (M.O.ι.fromNormalization ≫ π) (Sp.map i))
    (st : IsPullback v τ' τ (Sp.map i))
    (hu : (C.postBase (Sp.map i)).Equivariant M.action u)
    (e : (u ∣_ R) ≫ f = f' ≫ v) (hs : C.Saturated (u ⁻¹ᵁ R)) [Surjective f']
    (hf : C.Invariant (u ⁻¹ᵁ R) f') (ht : f' ≫ τ' = (u ⁻¹ᵁ R).ι ≫ π') :
    M.action.Saturated R ∧ Surjective f ∧ M.action.Invariant R f ∧
      f ≫ τ = R.ι ≫ M.O.ι.fromNormalization ≫ π := by
  obtain ⟨hsR, hi⟩ := M.reflect_window sq hu e hs hf
  refine ⟨hsR, ?_, hi, ?_⟩
  · have := (field_projection_flat_surjective st).2
    have : Surjective ((u ∣_ R) ≫ f) := by rw [e]; infer_instance
    exact Surjective.of_comp (u ∣_ R) f
  · have sr := (isPullback_morphismRestrict u R).paste_vert sq
    obtain ⟨_, _⟩ := field_projection_flat_surjective sr
    have := Flat.epi_of_flat_of_surjective (u ∣_ R)
    apply (cancel_epi (u ∣_ R)).mp
    rw [← Category.assoc, e, Category.assoc, st.w, ← Category.assoc, ht, sr.w]

end NormalModification

#print axioms AtlasAction.Equivariant.invariant_preimage_iff
#print axioms AtlasAction.Equivariant.invariant_of_comparison
#print axioms AtlasAction.saturated_iff_of_field
#print axioms AtlasAction.invariant_of_field
#print axioms NormalModification.reflect_window
#print axioms NormalModification.reflect_window_over

end Positive.Whole
