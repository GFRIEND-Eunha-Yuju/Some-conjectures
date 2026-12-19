import WholeInvariantOpen
import WholeCoverSaturation

/-! # The common open with the projective model in Proposition 4.2

A dominant map on one invariant patch of the finite cover suffices. Pull
back the common open, then intersect with the inverse image of the dense
isomorphism locus. The intersection need not contain a whole fibre of the
cover. It is invariant, nonempty, and the map stays dominant. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive.Whole.AtlasAction
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {S B X Y W : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}
  (A : AtlasAction D a π)

/-- Shrinking an open by a dense open gives a dominant inclusion. -/
theorem dense_shrink (M E : X.Opens) (hd : Dense (E : Set X)) :
    IsDominant (X.homOfLE (inf_le_left : M ⊓ E ≤ M)) := by
  constructor
  apply (hd.preimage M.ι.isOpenMap).mono
  intro x hx
  exact ⟨⟨x.1, x.2, hx⟩, Subtype.ext (X.homOfLE_apply _ _)⟩

/-- The common open is `U` in the auxiliary model `W`, with a dominant
map `j` to the projective model. Neither the preliminary patch nor the
common open needs to be contained in the desired isomorphism locus. -/
theorem common_window (E : X.Opens) (he : A.Saturated E) (hd : Dense (E : Set X))
    (M : X.Opens) (hm : A.Saturated M) (f : M.toScheme ⟶ W) [IsDominant f]
    (hi : A.Invariant M f) (τ : W ⟶ B) (hf : f ≫ τ = M.ι ≫ π)
    (U : W.Opens) (j : U.toScheme ⟶ Y) [IsDominant j] [Nonempty Y]
    (ρ : Y ⟶ B) (hj : j ≫ ρ = U.ι ≫ τ) :
    ∃ (L : X.Opens) (_ : A.Saturated L) (_ : (L : Set X).Nonempty) (_ : L ≤ E)
      (g : L.toScheme ⟶ Y) (_ : IsDominant g), g ≫ ρ = L.ι ≫ π ∧ A.Invariant L g := by
  let H := targetOpen M f U
  let L := H ⊓ E
  let k := X.homOfLE (show L ≤ H from inf_le_left)
  let r := restrictTarget M f U
  have : IsDominant r := isDominant_restrictTarget M f U
  have : IsDominant k := dense_shrink H E hd
  let g := k ≫ r ≫ j
  have hg : IsDominant g := by unfold g; infer_instance
  have hsat := (A.saturated_targetOpen M hm f hi U).inf he
  obtain ⟨z⟩ := g.denseRange.nonempty
  refine ⟨L,hsat,⟨z.1,z.2⟩,inf_le_right,g,hg,?_,?_⟩
  · simp only [g,k,r,L,H,Category.assoc,hj,restrictTarget_ι_assoc,hf,
      Scheme.homOfLE_ι_assoc]
  · intro P t x y h
    have h' : Carries A.act t ((x ≫ k) ≫ H.ι) ((y ≫ k) ≫ H.ι) := by
      simpa only [k,Category.assoc,Scheme.homOfLE_ι] using h
    have w : (y ≫ k) ≫ r = (x ≫ k) ≫ r := A.invariant_restrictTarget M f hi U h'
    simpa only [g,Category.assoc] using congrArg (· ≫ j) w

#print axioms dense_shrink
#print axioms common_window
end
end Positive.Whole.AtlasAction
