import TestEtale50Open

/-! # Rigidity on the entire smooth arrow resolution

No action or graph on a normal model occurs in the test for equality.
We compare ordinary morphisms of the two pulled-back covers.  The open
identification is intrinsic to the old cover and the object resolution.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Resolved Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50
open Strict46 Strict49
variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B} {Y V P : Scheme.{0}}
  {O : B.U.Opens} {p : Y ⟶ B.U}
namespace Stage
variable (A : Stage I O p) (e : V ⟶ Y)

abbrev back := A.v e ≫ pullback.fst e A.m

theorem old_cart : IsPullback (A.back e) (A.f e) e (A.T.u ≫ A.m) :=
  (IsPullback.of_hasPullback (A.q e) A.T.u).paste_horiz (IsPullback.of_hasPullback e A.m)

theorem old_open : A.T.M.j ≫ A.T.u ≫ A.m = A.j := by
  have := A.iso
  rw [← Category.assoc,A.T.res.comm]; exact A.F.old_square A.E.comm

/-- The tautological map, fixed before any sheet action or transfer. -/
def openSheet : pullback e A.j ⟶ pullback (A.q e) A.T.u :=
  (A.old_cart e).lift (pullback.fst e A.j) (pullback.snd e A.j ≫ A.T.M.j)
    (by rw [Category.assoc,A.old_open,pullback.condition])

theorem sheet_cart : IsPullback (A.openSheet e) (pullback.snd e A.j) (A.f e) A.T.M.j := by
  apply IsPullback.of_right _ (IsPullback.lift_snd ..) (A.old_cart e)
  rw [IsPullback.lift_fst,A.old_open]; exact IsPullback.of_hasPullback e A.j

variable {A e} {ρ : pullback e A.j ⟶ Sp ℂ}
  {C : AtlasAction B (pullback.snd e A.j ≫ O.ι) ρ}

theorem Transfer.g_eq (T : A.Transfer e (pullback.fst e A.j) (pullback.snd e A.j) C) :
    T.g = A.openSheet e := by
  apply (A.old_cart e).hom_ext
  · unfold openSheet back
    rw [IsPullback.lift_fst,← Category.assoc,T.agrees,T.oldLeg]
  · exact T.restrictedSmooth.w.trans (IsPullback.lift_snd ..).symm

variable (A e)
/-- Over the window, the arrow resolution itself contributes no choices. -/
theorem lift_unique (r : P ⟶ pullback B.t O.ι) {b c : P ⟶ A.arrows.P.Y}
    (hb : b ≫ A.arrows.d = r ≫ pullback.fst B.t O.ι)
    (hc : c ≫ A.arrows.d = r ≫ pullback.fst B.t O.ι) : b = c := by
  let a := r ≫ pullback.fst B.t O.ι
  have ra : range a ⊆ range (arrowOpen B O).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    have ht : B.t (a z) ∈ O := by
      change (a ≫ B.t) z ∈ O
      rw [Category.assoc,pullback.condition]
      exact ((r ≫ pullback.snd B.t O.ι) z).property
    exact ⟨(SetLike.ext_iff.mp A.E.input.sat (a z)).mpr ht,ht⟩
  exact unique_over_open A.arrows.res.isPullback (i := IsOpenImmersion.lift _ _ ra)
    (hb.trans (IsOpenImmersion.lift_fac ..).symm) (hc.trans (IsOpenImmersion.lift_fac ..).symm)

/-- The input morphisms need neither be invertible nor admit compatible
normal-model graphs.  Only the values at open sheets are tested. -/
theorem arrow_ext [IsFinite e] [Etale e]
    {i j : pullback A.arrows.target (A.f e) ⟶ pullback A.arrows.source (A.f e)}
    (hi : i ≫ pullback.fst A.arrows.source (A.f e) = pullback.fst A.arrows.target (A.f e))
    (hj : j ≫ pullback.fst A.arrows.source (A.f e) = pullback.fst A.arrows.target (A.f e))
    (agree : ∀ {W : Scheme.{0}} (r : W ⟶ pullback B.t O.ι) (b : W ⟶ A.arrows.P.Y),
      b ≫ A.arrows.d = r ≫ pullback.fst B.t O.ι → ∀ (x : W ⟶ pullback e A.j),
      x ≫ pullback.snd e A.j = r ≫ pullback.snd B.t O.ι →
      ∀ h : b ≫ A.arrows.target = (x ≫ A.openSheet e) ≫ A.f e,
      Graph.run i b (x ≫ A.openSheet e) h = Graph.run j b (x ≫ A.openSheet e) h) : i = j := by
  let f := pullback.fst A.arrows.target (A.f e)
  let g := pullback.snd A.arrows.target (A.f e)
  let v := pullback.fst f A.arrows.P.j
  let w := pullback.snd f A.arrows.P.j
  have := Smooth.isReduced A.arrows.P.π
  have := Smooth.isReduced f
  have : IsDominant A.arrows.P.j := ⟨A.arrows.P.dense⟩
  have : IsDominant v := isDominant_fst_of_isPullback_open
    (IsPullback.of_hasPullback f A.arrows.P.j) f.isOpenMap
  apply ext_of_isDominant_of_isSeparated _ (hi.trans hj.symm) v
  let b := v ≫ f
  have eb : b ≫ A.arrows.d = w ≫ (arrowOpen B O).ι := by
    rw [show b = w ≫ A.arrows.P.j from pullback.condition,Category.assoc,A.arrows.res.comm]
  have hr : range ((b ≫ A.arrows.d) ≫ B.t) ⊆ range O.ι := by
    rw [eb,O.range_ι]; rintro _ ⟨z,rfl⟩; exact (w z).property.2
  let o := IsOpenImmersion.lift O.ι _ hr
  have ho : o ≫ O.ι = (b ≫ A.arrows.d) ≫ B.t := IsOpenImmersion.lift_fac ..
  let r := pullback.lift (b ≫ A.arrows.d) o ho.symm
  have hz : b ≫ A.arrows.target = (v ≫ g) ≫ A.f e := by
    rw [Category.assoc,Category.assoc,pullback.condition]
  have h : (v ≫ g) ≫ A.f e = o ≫ A.T.M.j := by
    rw [← hz]; apply unique_over_open A.T.base.isPullback (i := o)
    · simp only [Category.assoc,A.arrows.right,ho]
    · rw [Category.assoc,A.T.base.comm]
  let x := (A.sheet_cart e).lift (v ≫ g) o h
  have hx : x ≫ A.openSheet e = v ≫ g := IsPullback.lift_fst ..
  have h' := agree r b (pullback.lift_fst ..).symm x
    ((A.sheet_cart e).lift_snd .. |>.trans (pullback.lift_snd ..).symm) (by rw [hx,hz])
  unfold Graph.run at h'
  have hh : ∀ h, pullback.lift b (x ≫ A.openSheet e) (f := A.arrows.target) (g := A.f e) h = v := by
    intro h
    apply pullback.hom_ext
    · exact pullback.lift_fst ..
    · exact (pullback.lift_snd ..).trans hx
  rw [hh] at h'
  apply pullback.hom_ext
  · rw [Category.assoc,hi,Category.assoc,hj]
  · rw [Category.assoc,Category.assoc]; exact h'
end Stage
#print axioms Stage.sheet_cart
#print axioms Stage.Transfer.g_eq
#print axioms Stage.lift_unique
#print axioms Stage.arrow_ext
end Positive.TheoremSix.Isolated.Etale50
