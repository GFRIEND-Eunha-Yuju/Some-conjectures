import TestEtale50Transfer

/-! # Compatibility on the whole smooth arrow correspondence

Evaluate the actual isomorphism of pullbacks. Its value is forced on every
test scheme. This gives the unit and composition on the entire locus of
triangles (without any density hypothesis on that locus), and identifies
its restriction with the prescribed open transport. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Resolved Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50
open Strict46 Strict49

namespace Graph
variable {S X M Q V P W U : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
  {c : Q ⟶ D.U} {ρ : Q ⟶ Sp ℂ} {H : AtlasAction D a π}
  {q : Q ⟶ X} {u : M ⟶ X} {r : P ⟶ D.R} {x y : P ⟶ M}
  {v : V ⟶ Q} {e : V ⟶ M} {L : AtlasAction D c ρ}
  {i : pullback x e ⟶ pullback y e}

/-- The sheet obtained by actually applying the morphism `i`. -/
def run (i : pullback x e ⟶ pullback y e) (b : W ⟶ P) (z : W ⟶ V)
    (h : b ≫ x = z ≫ e) : W ⟶ V := pullback.lift b z h ≫ i ≫ pullback.snd y e

theorem pre_run (i : pullback x e ⟶ pullback y e) (b : W ⟶ P) (z : W ⟶ V)
    (h : b ≫ x = z ≫ e) (f : U ⟶ W) : f ≫ run i b z h =
    run i (f ≫ b) (f ≫ z) (by rw [Category.assoc,Category.assoc,h]) := by
  unfold run
  rw [← Category.assoc]; congr 1
  apply pullback.hom_ext <;> simp

theorem output (g : Graph L v r i) (b : W ⟶ P) (z : W ⟶ V) (h : b ≫ x = z ≫ e) :
    run i b z h ≫ e = b ≫ y ∧ Carries L.act (b ≫ r) (z ≫ v) (run i b z h ≫ v) := by
  unfold run
  rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc i,g.base,
    pullback.lift_fst_assoc,Category.assoc,Category.assoc]
  exact ⟨rfl,g.test b z h⟩

theorem run_eq_iff (g : Graph L v r i) (sq : IsPullback v e q u)
    (b : W ⟶ P) (z : W ⟶ V) (h : b ≫ x = z ≫ e) (w : W ⟶ V) :
    run i b z h = w ↔ w ≫ e = b ≫ y ∧ Carries L.act (b ≫ r) (z ≫ v) (w ≫ v) := by
  obtain ⟨p,t⟩ := g.output b z h
  exact ⟨by rintro rfl; exact ⟨p,t⟩,fun k ↦ sq.hom_ext (L.unique t k.2) (p.trans k.1.symm)⟩

theorem unit (g : Graph L v r i) (sq : IsPullback v e q u) (hl : L.Equivariant H q)
    (b : W ⟶ P) (z : W ⟶ V) (h : b ≫ x = z ≫ e)
    (hw : b ≫ x = b ≫ y) (ht : b ≫ r = b ≫ x ≫ u ≫ a ≫ D.unit) : run i b z h = z := by
  refine (g.run_eq_iff sq b z h z).mpr ⟨h.symm.trans hw,?_⟩
  have ha : (z ≫ v) ≫ c = b ≫ x ≫ u ≫ a := by
    rw [← hl.anchor,Category.assoc,← Category.assoc v q,sq.w,Category.assoc,
      ← Category.assoc z e,← h,Category.assoc]
  have k := L.unit (z ≫ v)
  rwa [← Category.assoc,ha,Category.assoc,Category.assoc,Category.assoc,← ht] at k
end Graph

namespace Stage.Transfer
variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B} {Y V W P : Scheme.{0}}
  {O : B.U.Opens} {p : Y ⟶ B.U} {ρ : W ⟶ Sp ℂ} {A : Stage I O p}
  {e : V ⟶ Y} {d : W ⟶ V} {w : W ⟶ O.toScheme} {C : AtlasAction B (w ≫ O.ι) ρ}
  (T : A.Transfer e d w C)

/-- Composition on any test of the triangle diagram, including nonreduced
and purely exceptional tests. No smoothness of the space of triangles. -/
theorem triangle (i j k : P ⟶ A.arrows.P.Y)
    (s : j ≫ A.arrows.target = i ≫ A.arrows.source)
    (u : k ≫ A.arrows.target = i ≫ A.arrows.target)
    (v : k ≫ A.arrows.source = j ≫ A.arrows.source)
    (h : (j ≫ A.arrows.d) ≫ B.t = (i ≫ A.arrows.d) ≫ B.s)
    (m : k ≫ A.arrows.d = B.join (j ≫ A.arrows.d) (i ≫ A.arrows.d) h)
    (z : P ⟶ pullback (A.q e) A.T.u) (hz : i ≫ A.arrows.target = z ≫ A.f e) :
    Graph.run T.arrow.hom k z (u.trans hz) =
      Graph.run T.arrow.hom j (Graph.run T.arrow.hom i z hz)
        (s.trans (T.forward.output i z hz).1.symm) := by
  obtain ⟨p,t⟩ := T.forward.output i z hz
  obtain ⟨q,r⟩ := T.forward.output j _ (s.trans p.symm)
  refine (T.forward.run_eq_iff T.cart k z _ _).mpr ⟨q.trans v.symm,?_⟩
  rw [m]; exact T.L.cocycle h t r

/-- No choice of smooth lifts is required on the open: the two endpoints
are forced by the open immersion and the two base equations. -/
theorem on_open (b : P ⟶ A.arrows.P.Y) (x y : P ⟶ W)
    (h : Carries C.act (b ≫ A.arrows.d) x y) :
    ∃ hx : b ≫ A.arrows.target = (x ≫ T.g) ≫ A.f e,
      Graph.run T.arrow.hom b (x ≫ T.g) hx = y ≫ T.g := by
  have ht : b ≫ A.arrows.target = (x ≫ T.g) ≫ A.f e := by
    apply unique_over_open A.T.base.isPullback (i := x ≫ w)
    · rw [Category.assoc,A.arrows.right,← Category.assoc,(C.ends h).1,Category.assoc]
    · rw [Category.assoc x T.g,T.restrictedSmooth.w,← Category.assoc x w,
        Category.assoc,A.T.base.comm]
  refine ⟨ht,(T.forward.run_eq_iff T.cart b (x ≫ T.g) ht _).mpr ⟨?_,?_⟩⟩
  · apply unique_over_open A.T.base.isPullback (i := y ≫ w)
    · rw [Category.assoc y T.g,T.restrictedSmooth.w,← Category.assoc y w,
        Category.assoc,A.T.base.comm]
    · rw [Category.assoc,A.arrows.left,← Category.assoc,← (C.ends h).2.1,Category.assoc]
  · rw [Category.assoc,T.agrees,Category.assoc,T.agrees]; exact T.prescribed h
end Stage.Transfer

#print axioms Graph.pre_run
#print axioms Graph.run_eq_iff
#print axioms Graph.unit
#print axioms Stage.Transfer.triangle
#print axioms Stage.Transfer.on_open
end Positive.TheoremSix.Isolated.Etale50
