import WholeSpreadInvariant

/-! # Proposition 4.2: one action for the whole diagram

On a tower carrying the three spread maps we spread a single operator on
V.  The unit and multiplication laws, equivariance over N, stability of
the open image, and invariance of its map to Y hold for this *same*
operator on a common tail. The cover is never restricted to the open. -/
open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence.Spread
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}

/-- Convert the transport equations to saturation and invariance on the
actual open image, without any dominance hypothesis at a model stage. -/
theorem WindowOperator.image [GroupoidLaws D] {V X Y B : Scheme.{0}}
    {a : V ⟶ D.U} {π : V ⟶ B} {E : AtlasAction D a π}
    {j : X ⟶ V} [IsOpenImmersion j] {g : X ⟶ Y} (h : WindowOperator E.act j g) :
    E.Saturated (j ''ᵁ ⊤) ∧
    E.Invariant (j ''ᵁ ⊤) (AtlasAction.openImageMap j ⊤ ((⊤ : X.Opens).ι ≫ g)) := by
  obtain ⟨H,he,hg⟩ := h.action
  have hs : H.Saturated ⊤ := by simp only [AtlasAction.Saturated, Scheme.Hom.preimage_top]
  refine ⟨he.saturated_image hs, he.invariant_image ?_⟩
  intro P r x y hh
  obtain ⟨e,k⟩ := hh
  rw [← Category.assoc, ← k, Category.assoc, hg, pullback.lift_snd_assoc, Category.assoc]

namespace ActionSpread
variable {I : Type} [Preorder I] [OrderTop I] [Stages I] {X V N Y B : Tower I}
  [X.Good] [V.Good] [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
  {a : ∀ i, N.obj i ⟶ D.U} (ha : N.Natural (Tower.const I D.U) a)
  {ρ : ∀ i, N.obj i ⟶ B.obj i} (hρ : N.Cartesian B ρ)
  (hft : ∀ i, LocallyOfFiniteType (ρ i))
  {s : ∀ i, B.obj i ⟶ S} (hs : ∀ i, a i ≫ D.p = ρ i ≫ s i)
  (C : ∀ i, AtlasAction D (a i) (ρ i))
  (hn : (arrows D ha).Natural N (fun i ↦ (C i).act))
  {q : ∀ i, V.obj i ⟶ N.obj i} (hq : V.Cartesian N q)
  (hp : ∀ i, LocallyOfFinitePresentation (q i ≫ ρ i))
  {j : ∀ i, X.obj i ⟶ V.obj i} (hj : X.Cartesian V j)
  (hfp : ∀ i, LocallyOfFinitePresentation (j i))
  {g : ∀ i, X.obj i ⟶ Y.obj i} (hg : X.Natural Y g)
  {τ : ∀ i, Y.obj i ⟶ B.obj i} (hτ : Y.Cartesian B τ)
  (hyt : ∀ i, LocallyOfFiniteType (τ i)) (hw : ∀ i, g i ≫ τ i = j i ≫ q i ≫ ρ i)
  (E : AtlasAction D (q ⊤ ≫ a ⊤) (q ⊤ ≫ ρ ⊤))
  (he : E.Equivariant (C ⊤) (q ⊤)) (ho : WindowOperator E.act (j ⊤) (g ⊤))

include hρ hft hs hn hq hp hj hfp hg hτ hyt hw he ho in
/-- Choose a natural lift over the parameter tower before comparing any
relations. In particular, the equations for different actions cannot be
combined by silently identifying unrelated lifts at a fixed stage. -/
theorem eventually_diagram :
    ∀ᶠ i in stages I, ∃ F : AtlasAction D (q i ≫ a i) (q i ≫ ρ i),
      (E.compBase (B.map le_top)).Equivariant F (V.map le_top) ∧
      F.Equivariant (C i) (q i) ∧ WindowOperator F.act (j i) (g i) := by
  have hv := hq.natural.comp ha
  have hπ := hq.comp hρ
  have : (arrows D hv).Good := arrows_good hv
  obtain ⟨i,hi,h⟩ := (hπ.descends_natural hp ((snd_cartesian hv).natural.comp hπ.natural)
    E.act E.over).exists_stage
  obtain ⟨m,hm,hmπ,hmE⟩ := h hi
  have hm' : (arrows D (hv.after hi)).Natural (V.after hi) m := hm
  apply (Tower.eventually_after hi).mpr
  have hact := eventually_action (hv.after hi) hm' (hπ.after hi)
    (fun k ↦ by have := hp k.val; infer_instance) hmπ E hmE (b := fun k ↦ s k.val)
    (fun k ↦ by simp only [Category.assoc,hs])
  have heq := eventually_equivariant_operator (hv.after hi) (ha.after hi)
    (hq.natural.after hi) (fun _ ↦ rfl) (fun _ ↦ rfl) (hρ.after hi)
    (fun k ↦ hft k.val) hm' (hn.after hi) hmπ (fun k ↦ (C k.val).over)
    (by rw [hmE]; exact he.operator rfl)
  have hwin := eventually_window (hv.after hi) hm' (hj.after hi) (hg.after hi) (hτ.after hi)
    (fun k ↦ hfp k.val) (fun k ↦ hyt k.val) (fun k ↦ hw k.val) hmπ (by rw [hmE]; exact ho)
  filter_upwards [hact, heq, hwin] with k hk eq win
  obtain ⟨F,hF⟩ := hk
  have e : (arrows D hv).map (le_top (a := k.val)) ≫ F.act = E.act ≫ V.map le_top := by
    rw [hF, ← hmE]; exact hm (le_top (a := k))
  rw [arrows_map hv] at e
  refine ⟨F,fun h ↦ E.projects (anchor_map hv le_top) e h,?_,by rw [hF]; exact win⟩
  intro P r x y h
  exact F.projects rfl (by rw [hF]; exact eq) h

end ActionSpread
#print axioms WindowOperator.image
#print axioms ActionSpread.eventually_diagram
end
end Positive.Whole
