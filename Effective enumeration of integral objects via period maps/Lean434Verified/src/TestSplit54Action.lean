import TestSplit54

/-! # Equivariance of the reduced strict transform

The action on the universal arrow scheme preserves the reduced closure by
continuity and étaleness. Joint monicity then checks the groupoid identities
on arbitrary schemes, not just reduced points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated Strict46
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split54
open AtlasAction
variable {S X Z M T W : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ W}
  {b : M ⟶ D.U} {ρ : M ⟶ W} {c : Z ⟶ D.U} {z : Z ⟶ W}
  {A : AtlasAction D a π} {B : AtlasAction D b ρ} {C : AtlasAction D c z}

/-- A jointly monic pair detects both action laws. No reducedness or
    density hypotheses are needed once the universal lift is available. -/
theorem action_of_joint_mono {f : T ⟶ M} {q : T ⟶ Z}
    (joint : ∀ {P : Scheme.{0}} {x y : P ⟶ T}, x ≫ f = y ≫ f → x ≫ q = y ≫ q → x = y)
    (anchor : f ≫ b = q ≫ c) (m : pullback D.t (q ≫ c) ⟶ T)
    (left : Carries B.act (pullback.fst D.t (q ≫ c)) (pullback.snd D.t (q ≫ c) ≫ f) (m ≫ f))
    (right : Carries C.act (pullback.fst D.t (q ≫ c)) (pullback.snd D.t (q ≫ c) ≫ q) (m ≫ q)) :
    ∃! E : AtlasAction D (q ≫ c) (q ≫ z), E.Equivariant C q ∧ E.Equivariant B f := by
  have graph {P : Scheme.{0}} {r : P ⟶ D.R} {x y : P ⟶ T} :
      Carries m r x y ↔ Carries B.act r (x ≫ f) (y ≫ f) ∧ Carries C.act r (x ≫ q) (y ≫ q) := by
    have step (e : r ≫ D.t = x ≫ q ≫ c) :
        Carries B.act r (x ≫ f) ((pullback.lift r x e ≫ m) ≫ f) ∧
        Carries C.act r (x ≫ q) ((pullback.lift r x e ≫ m) ≫ q) := by
      constructor
      · simpa only [Category.assoc,pullback.lift_fst,pullback.lift_snd_assoc] using
          B.pre left (pullback.lift r x e)
      · simpa only [Category.assoc,pullback.lift_fst,pullback.lift_snd_assoc] using
          C.pre right (pullback.lift r x e)
    constructor
    · rintro ⟨e,rfl⟩; exact step e
    · rintro ⟨l,h⟩
      have e : r ≫ D.t = x ≫ q ≫ c := by rw [← Category.assoc]; exact (C.ends h).1
      exact ⟨e,joint (B.unique (step e).1 l) (C.unique (step e).2 h)⟩
  let E : AtlasAction D (q ≫ c) (q ≫ z) := {
    act := m
    source := by simpa only [Category.assoc] using (C.ends right).2.1
    «over» := by simpa only [Category.assoc] using (C.ends right).2.2
    unit := by
      intro P x
      apply graph.mpr
      constructor
      · simpa only [Category.assoc,← Category.assoc f b,anchor] using B.unit (x ≫ f)
      · simpa only [Category.assoc] using C.unit (x ≫ q)
    cocycle := by
      intro P r s x y u e h k
      obtain ⟨l₁,r₁⟩ := graph.mp h
      obtain ⟨l₂,r₂⟩ := graph.mp k
      exact graph.mpr ⟨B.cocycle e l₁ l₂,C.cocycle e r₁ r₂⟩ }
  refine ⟨E,⟨?_,?_⟩,?_⟩
  · intro P r x y h; exact (graph.mp h).2
  · intro P r x y h; exact (graph.mp h).1
  · rintro G ⟨g,h⟩
    have eq : G.act = m := joint (B.unique (h G.universal_carries) left)
      (C.unique (g G.universal_carries) right)
    cases G
    cases eq
    rfl

variable {p : M ⟶ X} {i : Z ⟶ X} {O : Z.Opens}

/-- The reduced closure in the fibre product carries the unique action for
    which both projections are equivariant. This also works for nonmonic `i`. -/
theorem closure_action (hp : B.Equivariant A p) (hi : C.Equivariant A i)
    (sat : C.Saturated O) (j : T ⟶ pullback p i) [IsClosedImmersion j]
    [AlgebraicGeometry.IsReduced T]
    (hr : range j = closure ((pullback.snd p i ⁻¹ᵁ O : (pullback p i).Opens) : Set ↥(pullback p i : Scheme.{0})))
    (hd : Dense (((j ≫ pullback.snd p i) ⁻¹ᵁ O : T.Opens) : Set T)) :
    ∃! E : AtlasAction D ((j ≫ pullback.snd p i) ≫ c) ((j ≫ pullback.snd p i) ≫ z),
      E.Equivariant C (j ≫ pullback.snd p i) ∧ E.Equivariant B (j ≫ pullback.fst p i) := by
  let q := j ≫ pullback.snd p i
  let f := j ≫ pullback.fst p i
  have sq : f ≫ p = q ≫ i := by unfold f q; rw [Category.assoc,pullback.condition,Category.assoc]
  have anchor : f ≫ b = q ≫ c := by
    rw [← hp.anchor,← hi.anchor,← Category.assoc,sq,Category.assoc]
  let t := pullback.snd D.t (q ≫ c)
  let r := pullback.fst D.t (q ≫ c)
  have et : r ≫ D.t = (t ≫ q) ≫ c := by rw [Category.assoc t q c]; exact pullback.condition
  have eb : r ≫ D.t = (t ≫ f) ≫ b := by rw [Category.assoc t f b,anchor]; exact pullback.condition
  let u := pullback.lift r (t ≫ q) et ≫ C.act
  let v := pullback.lift r (t ≫ f) eb ≫ B.act
  have hu : Carries C.act r (t ≫ q) u := ⟨et,rfl⟩
  have hv : Carries B.act r (t ≫ f) v := ⟨eb,rfl⟩
  have eq : v ≫ p = u ≫ i := by
    have k := hp hv
    rw [Category.assoc t f,sq,← Category.assoc t q] at k
    exact A.unique k (hi hu)
  let w := pullback.lift v u eq
  have d : Dense ((u ⁻¹ᵁ O : (pullback D.t (q ≫ c)).Opens) : Set ↥(pullback D.t (q ≫ c) : Scheme.{0})) := by
    rw [sat.preimage_eq hu,Scheme.Hom.comp_preimage]
    exact hd.preimage t.isOpenMap
  have sub : range w ⊆ range j := by
    rw [hr]
    have hw : MapsTo w ((u ⁻¹ᵁ O : (pullback D.t (q ≫ c)).Opens) : Set ↥(pullback D.t (q ≫ c) : Scheme.{0}))
        ((pullback.snd p i ⁻¹ᵁ O : (pullback p i).Opens) : Set ↥(pullback p i : Scheme.{0})) := by
      intro x hx
      change (w ≫ pullback.snd p i) x ∈ O
      rw [pullback.lift_snd]; exact hx
    rintro _ ⟨x,rfl⟩
    exact hw.closure w.continuous (d x)
  have := Smooth.isReduced t
  obtain ⟨m,hm⟩ := IsClosedImmersion.exists_lift_of_reduced w j sub
  refine action_of_joint_mono (f := f) (q := q) ?_ anchor m ?_ ?_
  · intro P x y l h
    apply (cancel_mono j).mp
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc]; exact l
    · rw [Category.assoc,Category.assoc]; exact h
  · unfold f
    rw [← Category.assoc m,hm,pullback.lift_fst]; exact hv
  · unfold q
    rw [← Category.assoc m,hm,pullback.lift_snd]; exact hu

end Positive.Whole.Split54
end
