import WholeOverField
import WholeSection
import OAI.NumberTheory.Vojta.Geometry.LineBundle.InvertibleSheaves

/-! # Keeping a target and its chosen hyperplane sections over a common field

The canonical line is compared only up to isomorphism. One choice of comparison
works for every exponent and every section. In stalkwise frames its `m`-th power
multiplies the pulled-back section by `u ^ m`; in particular the nonvanishing
open is the inverse image of the original one. No new power is chosen from bigness.
-/

open AlgebraicGeometry CategoryTheory Bridge434.Jac
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry

namespace Positive.Whole

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}}

/-- Pull the given global section along a flat surjection, using the specified
comparison of framed lines. Faithful flatness on stalks detects zero. -/
theorem pull_nonzero_section (b : Y ⟶ X) [Flat b] [Surjective b]
    {L : X.Line} {M : Y.Line} (v : Y.Rawˣ) (hv : Y.principalLine v * b.lineMap L = M)
    (s : Γ(Bridge.sheaf L, ⊤)) (hs : s ≠ 0) :
    ∃ t : Γ(Bridge.sheaf M, ⊤), t ≠ 0 ∧
      (Line.sections M t).val = v.val * b.rawMap (Line.sections L s).val ∧
      Y.unitOpen (Line.sections M t).val = b ⁻¹ᵁ X.unitOpen (Line.sections L s).val := by
  have inj : Function.Injective b.rawMap := by
    intro r r' h
    funext x
    obtain ⟨y, rfl⟩ := b.surjective x
    exact (b.faithfullyFlat_mapOs y).injective (congrFun h y)
  have hr := (Line.sections L s).property
  have hreg : M.Reg (v.val * b.rawMap (Line.sections L s).val) := by
    rw [← hv]
    exact LineBundle.reg_principalLine_mul.mpr (hr.pull b)
  obtain ⟨t, ht⟩ := (Line.sections M).surjective ⟨_, hreg⟩
  have he : (Line.sections M t).val = v.val * b.rawMap (Line.sections L s).val :=
    congrArg Subtype.val ht
  refine ⟨t, ?_, he, ?_⟩
  · intro ht0
    subst t
    apply hs
    apply (Line.sections L).injective
    apply Subtype.ext
    change (Line.sections L s).val = 0
    apply inj
    rw [map_zero]
    apply (v.mul_right_inj).mp
    rw [mul_zero]
    exact he.symm
  · rw [he, Scheme.unitOpen_mul, Scheme.unitOpen_coe_unit, top_inf_eq, hr.preimage_unitOpen]

variable {K F : IntermediateField ℚ ℂ} {σ : K →+* F}
  {π : X ⟶ Sp K} {π' : Y ⟶ Sp F} {b : Y ⟶ X}

/-- The hyperplane belongs to the original embedding, with unchanged coordinates. -/
theorem pullLine_embeddingBase (sq : IsPullback b π' π (Sp.map σ))
    (e : ProjectiveEmbedding π) : pullLine (embeddingBase sq e) = b.lineMap (pullLine e) := by
  change (b ≫ e.j).lineMap (PSpace.O1 e.ι) = _
  rw [Scheme.Hom.comp_lineMap]
  rfl

/-- A single comparison of canonical lines pulls back all specified sections,
including their nonvanishing opens, at their original exponents. -/
def PullsHyperplaneSections (sq : IsPullback b π' π (Sp.map σ))
    (e : ProjectiveEmbedding π) : Prop :=
  ∃ u : Y.Rawˣ, Y.principalLine u * b.lineMap (canonical π) = canonical π' ∧
    ∀ (m : ℕ) (s : Γ(Bridge.sheaf (canonical π ^ m / pullLine e), ⊤)), s ≠ 0 →
      ∃ t : Γ(Bridge.sheaf (canonical π' ^ m / pullLine (embeddingBase sq e)), ⊤),
        t ≠ 0 ∧ (Line.sections _ t).val = u.val ^ m * b.rawMap (Line.sections _ s).val ∧
        Y.unitOpen (Line.sections _ t).val = b ⁻¹ᵁ X.unitOpen (Line.sections _ s).val

variable [Smooth π] [IsIntegral X]

/-- No smoothness or integrality hypothesis on the chosen pullback is needed
for the comparison of sections. -/
theorem hyperplane_sections_baseChange (sq : IsPullback b π' π (Sp.map σ))
    (e : ProjectiveEmbedding π) : PullsHyperplaneSections sq e := by
  have : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
  have : Flat b := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  obtain ⟨u, hu⟩ := LineBundle.isomorphic_iff.mp (canonical_baseChange sq (constRdim π)).symm
  refine ⟨u, hu, ?_⟩
  intro m s hs
  have hv : Y.principalLine (u ^ m) * b.lineMap (canonical π ^ m / pullLine e) =
      canonical π' ^ m / pullLine (embeddingBase sq e) := by
    rw [map_pow, map_div, map_pow, ← mul_div_assoc, ← mul_pow, hu, pullLine_embeddingBase]
  exact pull_nonzero_section b (u ^ m) hv s hs

/-- The certificate-level form, still using the same witness `m`. -/
theorem HyperplaneSection.baseChange [Smooth π'] [IsIntegral Y] {e : ProjectiveEmbedding π}
    (h : HyperplaneSection e) (sq : IsPullback b π' π (Sp.map σ)) :
    HyperplaneSection (embeddingBase sq e) := by
  obtain ⟨m, hm, s, hs⟩ := h
  obtain ⟨_, _, pull⟩ := hyperplane_sections_baseChange sq e
  obtain ⟨t, ht, _⟩ := pull m s hs
  exact ⟨m, hm, t, ht⟩

/-- Upgrade any prescribed cartesian model, as used for simultaneous arrow descent.
The source embedding gives projectivity and its section already implies general type. -/
theorem target_to_model [GeometricallyIrreducible π]
    (sq : IsPullback b π' π (Sp.map σ)) (e : ProjectiveEmbedding π)
    (hd : 0 < topologicalKrullDim X) (h : HyperplaneSection e) :
    ∃ (_ : Smooth π') (_ : IsIntegral Y) (_ : GeometricallyIntegral π')
      (_ : IsProjective π') (_ : IsProper π') (_ : Surjective b),
      topologicalKrullDim Y = topologicalKrullDim X ∧ 0 < topologicalKrullDim Y ∧
      Big (canonical π') ∧ HyperplaneSection (embeddingBase sq e) ∧ PullsHyperplaneSections sq e := by
  have hs : Smooth π' := MorphismProperty.of_isPullback sq (by infer_instance)
  have hg : GeometricallyIrreducible π' := MorphismProperty.of_isPullback sq (by infer_instance)
  have hgi : GeometricallyIntegral π' := by
    constructor
    intro L _ f Z t p sq'
    have : Smooth p := MorphismProperty.of_isPullback sq' hs
    have : GeometricallyIrreducible p := MorphismProperty.of_isPullback sq' hg
    have : IrreducibleSpace Z := GeometricallyIrreducible.irreducibleSpace_of_subsingleton p
    exact integral_of_connected p
  have hi := GeometricallyIntegral.isIntegral_of_subsingleton π'
  let e' := embeddingBase sq e
  have hp : IsProjective π' :=
    ⟨⟨e'.ι, Finite.of_surjective e'.index e'.index.surjective, e'.j, e'.closed⟩⟩
  have hpr := IsProjective.isProper π'
  have hb : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
  have hdim := target_dimension_baseChange sq
  have h' := h.baseChange sq
  exact ⟨hs, hi, hgi, hp, hpr, hb, hdim, hdim.symm ▸ hd, big_canonical_of_hasSection h'.hasSection,
    h', hyperplane_sections_baseChange sq e⟩

/-- Construct the target over any prescribed extension `F ≥ K`. The returned square
is the one used for the embedding and for every fixed-degree section comparison. -/
theorem target_over_extension (hKF : K ≤ F) (W : SchFT K)
    [Smooth W.π] [IsIntegral W.X] [GeometricallyIrreducible W.π]
    (e : ProjectiveEmbedding W.π) (hd : 0 < topologicalKrullDim W.X) (h : HyperplaneSection e) :
    ∃ (V : SchFT F) (p : V.X ⟶ W.X)
      (sq : IsPullback p V.π W.π (Sp.map (IntermediateField.inclusion hKF).toRingHom))
      (_ : Smooth V.π) (_ : IsIntegral V.X) (_ : GeometricallyIntegral V.π)
      (_ : IsProjective V.π) (_ : IsProper V.π) (_ : Surjective p),
      topologicalKrullDim V.X = topologicalKrullDim W.X ∧ 0 < topologicalKrullDim V.X ∧
      Big (canonical V.π) ∧ HyperplaneSection (embeddingBase sq e) ∧ PullsHyperplaneSections sq e := by
  let f := Sp.map (IntermediateField.inclusion hKF).toRingHom
  exact ⟨W.baseChange f, (W.cart f).hom, (W.cart f).pb, target_to_model (W.cart f).pb e hd h⟩

#print axioms pull_nonzero_section
#print axioms pullLine_embeddingBase
#print axioms PullsHyperplaneSections
#print axioms hyperplane_sections_baseChange
#print axioms HyperplaneSection.baseChange
#print axioms target_to_model
#print axioms target_over_extension

end Positive.Whole
