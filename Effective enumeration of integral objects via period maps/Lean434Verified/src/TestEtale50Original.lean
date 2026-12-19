import TestEtale50Rigid

/-! # §6: the given resolution, a common resolution, and all its covers

The test for extension uses only the old cover and continuous window laws.
In particular the isomorphism is unique even among morphisms for which
no equivariant model, inverse or cocycle is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Resolved Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50
open Strict46 Strict49
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {Y V : Scheme.{0}}
  {O : B.U.Opens} {p : Y ⟶ B.U}

namespace Window
variable [GroupoidLaws B] (A : Stage I O p) (e : V ⟶ Y) [IsFinite e] [Etale e]
local notation "w" => pullback.snd e A.j

/-- A predicate on an ordinary morphism. No global graph, invertibility,
unit or triangle condition is included. -/
def Realizes (hb : I.base = B.p)
    {act : (complex A.E.input.unit_sat hb).arr.ratPt →
      (sheets I w).ratPt → (sheets I w).ratPt}
    (laws : (complex A.E.input.unit_sat hb).Laws (projection A.E.input.unit_sat hb w).pt act)
    (i : pullback A.arrows.target (A.f e) ⟶ pullback A.arrows.source (A.f e)) : Prop :=
  i ≫ pullback.fst A.arrows.source (A.f e) = pullback.fst A.arrows.target (A.f e) ∧
  ∀ {P : Scheme.{0}} (r : P ⟶ pullback B.t O.ι) (b : P ⟶ A.arrows.P.Y),
    b ≫ A.arrows.d = r ≫ pullback.fst B.t O.ι →
    ∀ (y : P ⟶ pullback e A.j) (hy : y ≫ w = r ≫ (action A.E.input.unit_sat).act),
      let x := (complex A.E.input.unit_sat hb).run laws r y hy
      ∃ hx : b ≫ A.arrows.target = (x ≫ A.openSheet e) ≫ A.f e,
        Graph.run i b (x ≫ A.openSheet e) hx = y ≫ A.openSheet e

/-- Inverting the *given* window action supplies all target sheets in the
rigidity test, before we know that either candidate admits an inverse. -/
theorem rigid (hb : I.base = B.p)
    {act : (complex A.E.input.unit_sat hb).arr.ratPt →
      (sheets I w).ratPt → (sheets I w).ratPt}
    (laws : (complex A.E.input.unit_sat hb).Laws (projection A.E.input.unit_sat hb w).pt act)
    {i j : pullback A.arrows.target (A.f e) ⟶ pullback A.arrows.source (A.f e)}
    (hi : Realizes A e hb laws i) (hj : Realizes A e hb laws j) : i = j := by
  have := ft I O
  have : GroupoidLaws (groupoid A.E.input.unit_sat hb) :=
    (action A.E.input.unit_sat).groupoid_laws (𝟙 _) (base_eq hb O)
  apply A.arrow_ext e hi.1 hj.1
  intro W r b h x hx hx'
  have sur : ∃ (y : W ⟶ pullback e A.j) (hy : y ≫ w = r ≫ (action A.E.input.unit_sat).act),
      (complex A.E.input.unit_sat hb).run laws r y hy = x := by
    exact ⟨_,_,(complex A.E.input.unit_sat hb).run_inverse' laws r x hx⟩
  obtain ⟨y,hy,eq⟩ := sur
  have ti := hi.2 r b h y hy
  have tj := hj.2 r b h y hy
  dsimp only at ti tj
  rw [eq] at ti tj
  exact ti.choose_spec.trans tj.choose_spec.symm

/-- One fixed transfer realizes the laws, and all morphisms realizing them
are equal to the underlying map of its smooth isomorphism. -/
theorem canonical (hb : I.base = B.p)
    {act : (complex A.E.input.unit_sat hb).arr.ratPt →
      (sheets I w).ratPt → (sheets I w).ratPt}
    (laws : (complex A.E.input.unit_sat hb).Laws (projection A.E.input.unit_sat hb w).pt act) :
    ∃ (C : AtlasAction B (w ≫ O.ι) (w ≫ O.ι ≫ I.obj.π))
      (T : A.Transfer e (pullback.fst e A.j) w C),
      Realizes A e hb laws T.arrow.hom ∧ ∀ i, Realizes A e hb laws i → i = T.arrow.hom := by
  obtain ⟨C,T,H⟩ := from_laws A e hb laws
  have t : Realizes A e hb laws T.arrow.hom := by
    refine ⟨T.forward.base,?_⟩
    intro P r b h y hy
    obtain ⟨c,hc,v⟩ := H r
    have z := v y hy
    rw [A.lift_unique r hc h,T.g_eq] at z
    exact z
  exact ⟨C,T,t,fun _ u ↦ rigid A e hb laws u t⟩

/-- The stage must come first; in particular the choice of exceptional
and arrow resolutions cannot depend on the cover, on a sheet or on `act`. -/
def Universal (A : Stage I O p) (hb : I.base = B.p) : Prop :=
  ∀ {V : Scheme.{0}} (e : V ⟶ Y) [IsFinite e] [Etale e]
    {act : (complex A.E.input.unit_sat hb).arr.ratPt →
      (sheets I (pullback.snd e A.j)).ratPt → (sheets I (pullback.snd e A.j)).ratPt}
    (laws : (complex A.E.input.unit_sat hb).Laws
      (projection A.E.input.unit_sat hb (pullback.snd e A.j)).pt act),
    ∃ (C : AtlasAction B (pullback.snd e A.j ≫ O.ι) (pullback.snd e A.j ≫ O.ι ≫ I.obj.π))
      (T : A.Transfer e (pullback.fst e A.j) (pullback.snd e A.j) C),
      Realizes A e hb laws T.arrow.hom ∧ ∀ i, Realizes A e hb laws i → i = T.arrow.hom
end Window

variable [GroupoidLaws R] [IsAffine R.U] (J : ComplexAtlas R) (hb : J.base = R.p)
  (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)

include dim in
/-- For the resolution in the input of §6 itself, not a substituted
resolution. The original section is recovered and surjectivity onto the
given model is proved from the density field of `P`. -/
theorem given_resolution {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {q : P.Y ⟶ J.reduced.obj.X} (hq : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π q) :
    letI := AtlasReduction.groupoid R
    ∃ A : Stage J.reduced J.reduced.obj.π.smoothLocus q, A.j = P.j ∧
      Window.Universal A (congrArg (fun π ↦ AtlasReduction.ι R.U ≫ π) hb) := by
  have := AtlasReduction.groupoid R
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have := J.reduced_obj_isReduced
  have := hq.projective
  let O := J.reduced.obj.π.smoothLocus
  have iq : IsIso (q ∣_ O) := by
    have k := (isIso_iff_range_subset_isoLocus hq.isPullback).mp (by infer_instance)
    rw [O.range_ι] at k
    exact isIso_restrict_iff.mpr k
  have eq : J.reduced.base = (AtlasReduction.atlas R).p :=
    congrArg (fun π ↦ AtlasReduction.ι R.U ≫ π) hb
  obtain ⟨E⟩ := (Strict49.original J dim).dominate eq q
  have sr : Surjective E.r := by
    constructor
    intro y
    change y ∈ range E.r
    rw [E.image,← O.range_ι,hq.preimage]
    exact P.dense y
  have := E.proj
  have := IsProjective.isProper E.K.π
  have := E.iso
  have := E.surj
  have hs := show Smooth (O.ι ≫ J.reduced.obj.π) from by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  obtain ⟨F⟩ := common E.input.unit_sat E.equiv hs E.dense
  obtain ⟨T⟩ := F.resolution hs
  obtain ⟨D⟩ := endpoints T E.input.dense
  let A : Stage J.reduced O q := ⟨iq,E,sr,F,T,T.joint E.comm,D⟩
  refine ⟨A,?_,by intro V e fe et act laws; exact Window.canonical A e eq laws⟩
  apply unique_over_open hq.isPullback (i := 𝟙 _)
  · exact (sectionOver_cartesian q O).w
  · rw [Category.id_comp,hq.comm]

include dim in
/-- For the glued intrinsic model the split and model are not additional inputs. -/
theorem original :
    letI := AtlasReduction.groupoid R
    ∃ (S : Split J.reduced) (M : Intrinsic S.complex)
      (A : Stage J.reduced J.reduced.obj.π.smoothLocus (entire S M.A.q)),
      Window.Universal A (congrArg (fun π ↦ AtlasReduction.ι R.U ≫ π) hb) := by
  have := AtlasReduction.groupoid R
  obtain ⟨S,M,_⟩ := Strict49.original_exists J hb dim
  obtain ⟨A⟩ := original_stage J hb dim S M
  exact ⟨S,M,A,by intro V e fe et act laws; exact Window.canonical A e _ laws⟩

#print axioms Window.rigid
#print axioms Window.canonical
#print axioms given_resolution
#print axioms original
end Positive.TheoremSix.Isolated.Etale50
