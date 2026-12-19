import WholeCoverDescent
import WholeModificationBase
import WholePatchDescent

/-! # Compatibility of the action through a tower of fixed models

The graph on a pullback can be tested on its two projections. Consequently
an equivariant map to the original scheme lifts equivariantly whenever the
lift respects the new base. We use this for *specified* pullback diagrams,
including diagrams where the anchors agree only after reassociation. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Q478.External
open OAI.NumberTheory.Transcendence
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4500
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}
section Models
variable {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F]
  {X₀ X XF : Scheme.{0}} {π : X₀ ⟶ Sp K} {ρ : X ⟶ Sp qbar} {πF : XF ⟶ Sp F}
  {v : X ⟶ X₀} {u : XF ⟶ X₀} {f : X ⟶ XF} {a₀ : X₀ ⟶ D.U} {a : X ⟶ D.U}
  {aF : XF ⟶ D.U} {A : AtlasAction D a₀ π} {C : AtlasAction D a ρ}

/-- The given geometric action compares to the base change over any
intermediate field, not just the original field of definition. -/
theorem intermediate_action (k : K ≤ F)
    (sf : IsPullback u πF π (Sp.map (IntermediateField.inclusion k).toRingHom))
    (sc : IsPullback f ρ πF (jointBase F)) (e : f ≫ u = v) (ea : u ≫ a₀ = aF)
    (h : (C.compBase (jointBase K)).Equivariant A v) :
    ∃ H : AtlasAction D aF πF,
      (H.compBase (Sp.map (IntermediateField.inclusion k).toRingHom)).Equivariant A u ∧
      (C.compBase (jointBase F)).Equivariant H f := by
  subst aF
  exact ⟨A.baseChange sf,A.baseChange_equivariant sf,AtlasAction.equivariant_to_stage h sf sc.w e⟩

/-- Lift an entire equivariant cover from a fixed stage without choosing
new geometric comparison maps. Both the action and the square are retained. -/
theorem extend_cover_model (k : K ≤ F)
    (sf : IsPullback u πF π (Sp.map (IntermediateField.inclusion k).toRingHom))
    (sc : IsPullback f ρ πF (jointBase F)) (e : f ≫ u = v)
    {H : AtlasAction D aF πF}
    (hH : (H.compBase (Sp.map (IntermediateField.inclusion k).toRingHom)).Equivariant A u)
    {V₀ V : Scheme.{0}} {q₀ : V₀ ⟶ X₀} {q : V ⟶ X} {b : V ⟶ V₀}
    (sq : IsPullback b q q₀ v) {R : AtlasAction D (q₀ ≫ a₀) (q₀ ≫ π)}
    {E : AtlasAction D (q ≫ a) (q ≫ ρ)} (hr : R.Equivariant A q₀)
    (he : (E.compBase (jointBase K)).Equivariant R b) :
    ∃ (VF : Scheme.{0}) (qF : VF ⟶ XF) (w : VF ⟶ V₀) (bF : V ⟶ VF)
      (G : AtlasAction D (qF ≫ aF) (qF ≫ πF)),
      IsPullback w qF q₀ u ∧ IsPullback bF q qF f ∧ bF ≫ w = b ∧
      G.Equivariant H qF ∧ (E.compBase (jointBase F)).Equivariant G bF := by
  let w := pullback.fst q₀ u
  let qF := pullback.snd q₀ u
  have sp : IsPullback w qF q₀ u := IsPullback.of_hasPullback q₀ u
  obtain ⟨bF,hb,eq⟩ := sp.exists_lift b (q ≫ f) (by rw [sq.w,Category.assoc,e])
  have sb : IsPullback bF q qF f := by
    apply IsPullback.of_right _ eq sp
    rw [hb,e]; exact sq
  obtain ⟨G,⟨hG,hp⟩,_⟩ := hr.existsUnique_baseChange_map sf sp hH
  refine ⟨_,qF,w,bF,G,sp,sb,hb,hp,?_⟩
  have hx := sp.paste_vert sf
  have ha := hG.anchor
  have hgc : ∀ {d : pullback q₀ u ⟶ D.U} (J : AtlasAction D d (qF ≫ πF)),
      w ≫ q₀ ≫ a₀ = d →
      (J.compBase (Sp.map (IntermediateField.inclusion k).toRingHom)).Equivariant R w →
      (E.compBase (jointBase F)).Equivariant J bF := by
    intro d J hd hj
    subst d
    rw [R.baseChange_unique hx J hj]
    exact AtlasAction.equivariant_to_stage he hx (sb.paste_vert sc).w hb
  intro P r x y hxy
  exact hgc G ha hG hxy
end Models

#print axioms intermediate_action
#print axioms extend_cover_model
end
end Positive.Whole
