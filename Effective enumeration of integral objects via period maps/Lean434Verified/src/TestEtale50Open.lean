import TestEtale50Coherence

/-! # Starting from continuous sheet transport, only over the good open

Use the actual complex action groupoid on the good open, with inertia.
The finite étale cover over the old model need not itself carry arrows.
No choice of an algebraic action on the restricted cover is an input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Resolved Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50.Window
open Strict46 Strict49
variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B} {Y V W P : Scheme.{0}} {O : B.U.Opens}

/-- On objects and arrows this is the genuine open sub-atlas. -/
def action (hO : (trivialAction I).Saturated O) : AtlasAction B O.ι (O.ι ≫ I.obj.π) := by
  have C := (trivialAction I).restrict hO
  rw [Category.comp_id] at C
  exact C

theorem ft (I : ComplexAtlas B) (O : B.U.Opens) : IsSFT (O.ι ≫ I.obj.π) := by
  have : IsSFT I.obj.π := I.objFT
  have := LocallyOfFiniteType.isLocallyNoetherian I.obj.π
  constructor

theorem base_eq (hb : I.base = B.p) (O : B.U.Opens) :
    O.ι ≫ B.p = (O.ι ≫ I.obj.π) ≫ 𝟙 (Sp ℂ) := by rw [Category.comp_id,← hb]

variable [GroupoidLaws B] (hO : (trivialAction I).Saturated O) (hb : I.base = B.p)

abbrev groupoid : Atlas (Sp ℂ) := by
  have := ft I O
  exact (action hO).groupoid (𝟙 _) (base_eq hb O)

def complex : ComplexAtlas (groupoid hO hb) where
  base := (groupoid hO hb).p
  compat := (groupoid hO hb).over
  objFT := ft I O
  arrFT := by
    let R := groupoid hO hb
    have : IsSFT R.p := ft I O
    have : IsFinite (pullback.lift R.s R.t R.over) := R.finite
    change IsSFT (R.s ≫ R.p)
    rw [← pullback.lift_fst_assoc R.s R.t R.over]
    constructor

/-- Fibre over the actual inverse of the good open. -/
abbrev sheets (I : ComplexAtlas B) (w : W ⟶ O.toScheme) [IsFinite w] : SchFT ℂ :=
  @SFT.mk _ W (w ≫ O.ι ≫ I.obj.π) (by have := ft I O; constructor)

abbrev projection (w : W ⟶ O.toScheme) [IsFinite w] : sheets I w ⟶ (complex hO hb).obj :=
  ⟨w,rfl⟩

omit [GroupoidLaws B] in
/-- No lift of an arrow to the smooth comparison has to be supplied even
in the test formula below. -/
theorem lift_arrow {p : Y ⟶ B.U} (A : Stage I O p) (r : P ⟶ pullback B.t O.ι) :
    ∃ b : P ⟶ A.arrows.P.Y, b ≫ A.arrows.d = r ≫ pullback.fst B.t O.ι := by
  let a := r ≫ pullback.fst B.t O.ι
  have ra : range a ⊆ range (arrowOpen B O).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    have ht : B.t (a z) ∈ O := by
      change (a ≫ B.t) z ∈ O
      rw [Category.assoc,pullback.condition]
      exact ((r ≫ pullback.snd B.t O.ι) z).property
    exact ⟨(SetLike.ext_iff.mp A.E.input.sat (a z)).mpr ht,ht⟩
  refine ⟨IsOpenImmersion.lift _ _ ra ≫ A.arrows.P.j,?_⟩
  rw [Category.assoc,A.arrows.res.comm,IsOpenImmersion.lift_fac]

variable {hO hb} {p : Y ⟶ B.U} (A : Stage I O p) (e : V ⟶ Y) [IsFinite e] [Etale e]
local notation "w" => pullback.snd e A.j

/-- Apply RET to continuous sheet laws on the canonical restriction of `e`.
A single action on the normal pullback and a single isomorphism on the
smooth arrow model are obtained. On every window arrow this isomorphism
acts by the inverse of the *specified* forward transport. -/
theorem from_laws (hb : I.base = B.p)
    {act : (complex A.E.input.unit_sat hb).arr.ratPt →
      (sheets I w).ratPt → (sheets I w).ratPt}
    (laws : (complex A.E.input.unit_sat hb).Laws (projection A.E.input.unit_sat hb w).pt act) :
    ∃ (C : AtlasAction B (w ≫ O.ι) (w ≫ O.ι ≫ I.obj.π))
      (T : A.Transfer e (pullback.fst e A.j) w C),
      ∀ {P : Scheme.{0}} (r : P ⟶ pullback B.t O.ι),
        ∃ b : P ⟶ A.arrows.P.Y, b ≫ A.arrows.d = r ≫ pullback.fst B.t O.ι ∧
        ∀ (y : P ⟶ pullback e A.j) (hy : y ≫ w = r ≫ (action A.E.input.unit_sat).act),
          let x := (complex A.E.input.unit_sat hb).run laws r y hy
          ∃ hx : b ≫ A.arrows.target = (x ≫ T.g) ≫ A.f e,
            Graph.run T.arrow.hom b (x ≫ T.g) hx = y ≫ T.g := by
  have := ft I O
  let H := action A.E.input.unit_sat
  let K := complex A.E.input.unit_sat hb
  let C := H.retCover (𝟙 _) (base_eq hb O) K laws
  obtain ⟨T⟩ := A.transfer e (IsPullback.of_hasPullback e A.j) C
  refine ⟨C,T,?_⟩
  intro P r
  obtain ⟨b,eq⟩ := lift_arrow A r
  refine ⟨b,eq,?_⟩
  intro y hy
  apply T.on_open
  rw [eq]
  exact (H.retCover_carries_iff (𝟙 _) (base_eq hb O) K laws r _ y
    (K.run_target laws r y hy)).mpr ⟨hy,rfl⟩

#print axioms lift_arrow
#print axioms from_laws
end Positive.TheoremSix.Isolated.Etale50.Window
