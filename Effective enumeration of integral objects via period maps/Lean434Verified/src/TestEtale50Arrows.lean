import TestEtale50Resolution

/-! # Transport on a resolved correspondence

No action on the resolving scheme is assumed. A lift of the two endpoints
is enough if their projections are related by the action on the normal
comparison. The isomorphism is on the entire scheme-valued arrow test. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50
open Strict46 Strict49

section Graph
variable {S X M Q V P : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
  {c : Q ⟶ D.U} {ρ : Q ⟶ Sp ℂ} {H : AtlasAction D a π}
  {q : Q ⟶ X} {u : M ⟶ X} {r s : P ⟶ D.R} {x y z : P ⟶ M}
  {v : V ⟶ Q} {e : V ⟶ M} {L : AtlasAction D c ρ}

/-- Graph on an actual pullback cover; `x` is the target, `y` the source. -/
structure Graph (L : AtlasAction D c ρ) (v : V ⟶ Q) (r : P ⟶ D.R)
    (i : pullback x e ⟶ pullback y e) : Prop where
  base : i ≫ pullback.fst y e = pullback.fst x e
  action : Carries L.act (pullback.fst x e ≫ r) (pullback.snd x e ≫ v)
    (i ≫ pullback.snd y e ≫ v)

namespace Graph
variable {i : pullback x e ⟶ pullback y e} {j : pullback y e ⟶ pullback z e}

/-- A graph can be tested after every further change of parameter. -/
theorem test (h : Graph L v r i) {W : Scheme.{0}} (b : W ⟶ P) (w : W ⟶ V)
    (hw : b ≫ x = w ≫ e) : Carries L.act (b ≫ r) (w ≫ v)
      (pullback.lift b w hw ≫ i ≫ pullback.snd y e ≫ v) := by
  have t := h.action.precomp (pullback.lift b w hw)
  rwa [pullback.lift_fst_assoc,pullback.lift_snd_assoc] at t

theorem comp (g : Graph L v s i) (h : Graph L v r j) (w : r ≫ D.t = s ≫ D.s) :
    Graph L v (D.join r s w) (i ≫ j) := by
  refine ⟨by rw [Category.assoc,h.base,g.base],?_⟩
  have t := h.action.precomp i
  rw [← Category.assoc,g.base] at t
  have k := L.cocycle (by rw [Category.assoc,Category.assoc,w]) g.action t
  rw [D.pre_join,Category.assoc i j]; exact k

theorem unique (sq : IsPullback v e q u) {j' : pullback x e ⟶ pullback y e}
    (g : Graph L v r i) (h : Graph L v r j') : i = j' := by
  apply pullback.hom_ext (g.base.trans h.base.symm)
  apply sq.hom_ext
  · rw [Category.assoc,Category.assoc]; exact L.unique g.action h.action
  · rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc,g.base,
      ← Category.assoc j',h.base]

private theorem exists_hom (sq : IsPullback v e q u) (hl : L.Equivariant H q)
    (h : Carries H.act r (x ≫ u) (y ≫ u)) :
    ∃ i : pullback x e ⟶ pullback y e, Graph L v r i := by
  let a := pullback.fst x e
  let b := pullback.snd x e
  have w : (b ≫ v) ≫ q = a ≫ x ≫ u := by
    rw [Category.assoc,sq.w,← Category.assoc,← pullback.condition,Category.assoc]
  obtain ⟨l,hq,hc⟩ := L.lift_graph hl.anchor (hl.operator hl.anchor) h a (b ≫ v) w
  let k := sq.lift l (a ≫ y) (hq.trans (Category.assoc ..).symm)
  have hk : k ≫ e = a ≫ y := sq.lift_snd ..
  have hv : k ≫ v = l := sq.lift_fst ..
  exact ⟨pullback.lift a k hk.symm,pullback.lift_fst ..,by rw [pullback.lift_snd_assoc,hv]; exact hc⟩

variable [GroupoidLaws D]
private theorem inverse (sq : IsPullback v e q u) {j' : pullback y e ⟶ pullback x e}
    (g : Graph L v r i) (h : Graph L v (r ≫ D.inv) j') : i ≫ j' = 𝟙 _ := by
  have t := h.action.precomp i
  rw [← Category.assoc i (pullback.fst y e),g.base] at t
  have k := L.reverse g.action
  rw [Category.assoc] at k
  apply pullback.hom_ext
  · rw [Category.assoc,h.base,g.base,Category.id_comp]
  apply sq.hom_ext
  · simp only [Category.assoc,Category.id_comp]; exact L.unique t k
  · rw [Category.assoc (i ≫ j'),Category.assoc (𝟙 _),Category.id_comp,← pullback.condition,
      ← Category.assoc,Category.assoc i j',h.base,g.base]

/-- The graph determines a unique isomorphism, including over the exceptional
fibres. The inverse is the graph for the inverse arrow. -/
theorem iso (sq : IsPullback v e q u) (hl : L.Equivariant H q)
    (h : Carries H.act r (x ≫ u) (y ≫ u)) :
    ∃! I : pullback x e ≅ pullback y e, Graph L v r I.hom ∧ Graph L v (r ≫ D.inv) I.inv := by
  obtain ⟨i,g⟩ := exists_hom sq hl h
  obtain ⟨j,f⟩ := exists_hom sq hl (H.reverse h)
  obtain ⟨k,t⟩ := exists_hom sq hl (H.reverse (H.reverse h))
  have ij := inverse sq g f
  have jk := inverse sq f t
  have ik : i = k := by rw [← Category.comp_id i,← jk,← Category.assoc,ij,Category.id_comp]
  exact ⟨⟨i,j,ij,by rw [ik,jk]⟩,⟨g,f⟩,fun _ h' ↦ Iso.ext (unique sq h'.1 g)⟩

omit [GroupoidLaws D] in
theorem cocycle (sq : IsPullback v e q u) {l : pullback x e ⟶ pullback z e}
    (w : r ≫ D.t = s ≫ D.s) (g : Graph L v s i) (h : Graph L v r j)
    (k : Graph L v (D.join r s w) l) : i ≫ j = l := unique sq (comp g h w) k
end Graph
end Graph
#print axioms Graph.iso
#print axioms Graph.cocycle
end Positive.TheoremSix.Isolated.Etale50
