import GermPresentation
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Definition 1.2 on the reduction of a complex atlas

Reduce both schemes in the presentation over the original base. Étaleness
makes the two endpoint squares cartesian. On analytic points both inclusions
are biholomorphic. We transport the representatives, including their actual
fibres, along these identifications and test horizontality on branch charts.
-/

noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Scheme.IdealSheafData
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

namespace Positive.PathGeneration
namespace AtlasReduction

variable {X Y S : Scheme.{0}}

/-- The closed reduced structure on the entire space. -/
abbrev red (X : Scheme.{0}) := (vanishingIdeal (⊤ : TopologicalSpace.Closeds X)).subscheme
abbrev ι (X : Scheme.{0}) : red X ⟶ X :=
  (vanishingIdeal (⊤ : TopologicalSpace.Closeds X)).subschemeι

theorem range_ι (X : Scheme.{0}) : Set.range (ι X) = univ := by
  rw [ι, range_subschemeι, coe_support_vanishingIdeal]
  rfl

theorem exists_lift [AlgebraicGeometry.IsReduced X] (f : X ⟶ Y) :
    ∃ l : X ⟶ red Y, l ≫ ι Y = f :=
  IsClosedImmersion.exists_lift_of_reduced f (ι Y) (by rw [range_ι]; exact subset_univ _)

def redMap (f : X ⟶ Y) : red X ⟶ red Y := (exists_lift (ι X ≫ f)).choose

@[reassoc] theorem redMap_ι (f : X ⟶ Y) : redMap f ≫ ι Y = ι X ≫ f :=
  (exists_lift (ι X ≫ f)).choose_spec

/-- The pullback to the reduction of the base is smooth over a reduced
scheme, so its first projection factors through the reduction of the source. -/
theorem square (f : X ⟶ Y) [Etale f] : IsPullback (ι X) (redMap f) f (ι Y) := by
  have : AlgebraicGeometry.IsReduced (pullback f (ι Y)) := Smooth.isReduced (pullback.snd f (ι Y))
  obtain ⟨l, hl⟩ := exists_lift (pullback.fst f (ι Y))
  refine IsPullback.mk' (redMap_ι f).symm (fun _ _ _ he _ ↦ (cancel_mono (ι X)).mp he) ?_
  intro T a b hab
  let g := pullback.lift a b hab ≫ l
  have hg : g ≫ ι X = a := by unfold g; rw [Category.assoc, hl, pullback.lift_fst]
  refine ⟨g, hg, (cancel_mono (ι Y)).mp ?_⟩
  rw [Category.assoc, redMap_ι, ← Category.assoc, hg, hab]

theorem etale (f : X ⟶ Y) [Etale f] : Etale (redMap f) :=
  MorphismProperty.of_isPullback (P := @Etale) (square f) inferInstance

variable (D : Atlas S)

@[reassoc] theorem base_eq : redMap D.s ≫ ι D.U ≫ D.p = redMap D.t ≫ ι D.U ≫ D.p := by
  rw [redMap_ι_assoc, redMap_ι_assoc, D.over]

abbrev pairs := pullback.lift
  (pullback.fst (ι D.U ≫ D.p) (ι D.U ≫ D.p) ≫ ι D.U)
  (pullback.snd (ι D.U ≫ D.p) (ι D.U ≫ D.p) ≫ ι D.U)
  (show _ ≫ D.p = _ ≫ D.p by rw [Category.assoc, Category.assoc, pullback.condition])

/-- The relation of the reduced atlas is the base change of the finite
relation, including all arrows with those endpoints. -/
theorem relation_square : IsPullback (ι D.R) (pullback.lift _ _ (base_eq D))
    (pullback.lift D.s D.t D.over) (pairs D) := by
  refine IsPullback.mk' ?_ (fun _ _ _ he _ ↦ (cancel_mono (ι D.R)).mp he) ?_
  · apply pullback.hom_ext
    · simp only [pairs, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, redMap_ι]
    · simp only [pairs, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, redMap_ι]
  intro T a b hab
  have hs := congrArg (· ≫ pullback.fst D.p D.p) hab
  have ht := congrArg (· ≫ pullback.snd D.p D.p) hab
  simp only [pairs, Category.assoc, pullback.lift_fst, pullback.lift_snd] at hs ht
  let l := (square D.t).lift a (b ≫ pullback.snd (ι D.U ≫ D.p) (ι D.U ≫ D.p))
    (by rw [Category.assoc]; exact ht)
  have hl : l ≫ ι D.R = a := (square D.t).lift_fst ..
  refine ⟨l, hl, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    apply (cancel_mono (ι D.U)).mp
    rw [Category.assoc, redMap_ι, ← Category.assoc, hl, hs, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd]
    exact (square D.t).lift_snd ..

abbrev fst := pullback.fst (redMap D.t) (redMap D.s)
abbrev snd := pullback.snd (redMap D.t) (redMap D.s)

theorem composable : (fst D ≫ ι D.R) ≫ D.t = (snd D ≫ ι D.R) ≫ D.s := by
  rw [Category.assoc, Category.assoc, ← redMap_ι, ← redMap_ι,
    ← Category.assoc, ← Category.assoc, fst, snd, pullback.condition]

def mul : pullback (redMap D.t) (redMap D.s) ⟶ red D.R :=
  (square D.t).lift (D.join _ _ (composable D)) (snd D ≫ redMap D.t)
    (by rw [D.join_t, Category.assoc, Category.assoc, redMap_ι])

@[reassoc] theorem mul_ι : mul D ≫ ι D.R = D.join _ _ (composable D) :=
  (square D.t).lift_fst ..

/-- Reduction of the object and arrow schemes over the unchanged base. -/
def atlas : Atlas S where
  U := red D.U
  R := red D.R
  p := ι D.U ≫ D.p
  s := redMap D.s
  t := redMap D.t
  «over» := base_eq D
  finite := MorphismProperty.of_isPullback (P := @IsFinite) (relation_square D) D.finite
  sourceEtale := etale D.s
  targetEtale := etale D.t
  unit := redMap D.unit
  inv := redMap D.inv
  unit_s := by
    apply (cancel_mono (ι D.U)).mp
    rw [Category.assoc, redMap_ι, redMap_ι_assoc, D.unit_s, Category.comp_id, Category.id_comp]
  unit_t := by
    apply (cancel_mono (ι D.U)).mp
    rw [Category.assoc, redMap_ι, redMap_ι_assoc, D.unit_t, Category.comp_id, Category.id_comp]
  inv_s := by
    apply (cancel_mono (ι D.U)).mp
    rw [Category.assoc, redMap_ι, redMap_ι_assoc, D.inv_s, redMap_ι]
  inv_t := by
    apply (cancel_mono (ι D.U)).mp
    rw [Category.assoc, redMap_ι, redMap_ι_assoc, D.inv_t, redMap_ι]
  mul := mul D
  mul_s := by
    apply (cancel_mono (ι D.U)).mp
    rw [Category.assoc, redMap_ι, mul_ι_assoc, D.join_s, Category.assoc,
      Category.assoc, redMap_ι]
  mul_t := (square D.t).lift_snd ..

section Composition
variable {T : Scheme.{0}}

abbrev arrow : (atlas D).R ⟶ D.R := ι D.R
abbrev object : (atlas D).U ⟶ D.U := ι D.U

@[reassoc] theorem source_ι : (atlas D).s ≫ object D = arrow D ≫ D.s := redMap_ι D.s
@[reassoc] theorem target_ι : (atlas D).t ≫ object D = arrow D ≫ D.t := redMap_ι D.t
@[reassoc] theorem unit_ι : (atlas D).unit ≫ arrow D = object D ≫ D.unit := redMap_ι D.unit
@[reassoc] theorem inv_ι : (atlas D).inv ≫ arrow D = arrow D ≫ D.inv := redMap_ι D.inv

theorem composable_ι {a b : T ⟶ (atlas D).R} (h : a ≫ (atlas D).t = b ≫ (atlas D).s) :
    (a ≫ arrow D) ≫ D.t = (b ≫ arrow D) ≫ D.s := by
  rw [Category.assoc, Category.assoc, ← target_ι, ← source_ι,
    ← Category.assoc, ← Category.assoc, h]

theorem join_ι (a b : T ⟶ (atlas D).R) (h : a ≫ (atlas D).t = b ≫ (atlas D).s) :
    (atlas D).join a b h ≫ arrow D =
      D.join (a ≫ arrow D) (b ≫ arrow D) (composable_ι D h) := by
  change (pullback.lift a b h ≫ mul D) ≫ ι D.R = _
  rw [Category.assoc, mul_ι, D.pre_join]
  apply Datum.join_congr (D := D)
  · exact pullback.lift_fst_assoc ..
  · exact pullback.lift_snd_assoc ..

/-- All original groupoid identities descend by cancellation of the closed
immersion. These identities are not required to transport analytic lifts. -/
theorem groupoid [GroupoidLaws D] : GroupoidLaws (atlas D) where
  left a := by
    apply (cancel_mono (arrow D)).mp
    simpa only [join_ι, Category.assoc, unit_ι, source_ι_assoc] using
      GroupoidLaws.left (D := D) (a ≫ arrow D)
  right a := by
    apply (cancel_mono (arrow D)).mp
    simpa only [join_ι, Category.assoc, unit_ι, target_ι_assoc] using
      GroupoidLaws.right (D := D) (a ≫ arrow D)
  inverse a := by
    apply (cancel_mono (arrow D)).mp
    simpa only [join_ι, Category.assoc, inv_ι, unit_ι, source_ι_assoc] using
      GroupoidLaws.inverse (D := D) (a ≫ arrow D)
  inverse' a := by
    apply (cancel_mono (arrow D)).mp
    simpa only [join_ι, Category.assoc, inv_ι, unit_ι, target_ι_assoc] using
      GroupoidLaws.inverse' (D := D) (a ≫ arrow D)
  assoc a b c h k := by
    apply (cancel_mono (arrow D)).mp
    simpa only [join_ι] using GroupoidLaws.assoc (D := D) (a ≫ arrow D) (b ≫ arrow D)
      (c ≫ arrow D) (composable_ι D h) (composable_ι D k)

end Composition

section Analytic
variable {U W : SchFT ℂ} (f : U ⟶ W) [IsClosedImmersion f.hom] (h : range f.hom = univ)

/-- A closed immersion with full support induces a homeomorphism on complex points. -/
def points : U.ratPt ≃ₜ W.ratPt := by
  have hs : Function.Surjective (f.pt : U.ratPt → W.ratPt) := by
    intro y
    apply (f.mem_range_analytic_pt y).mpr
    rw [h]
    exact mem_univ _
  exact (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨f.isEmbedding_pt _, hs⟩).homeomorph

theorem hol_points_symm (y : W.ratPt) : HolAt (points f h).symm y := by
  apply f.regAt_pt_comp_iff.mp
  change HolAt (fun z ↦ (points f h) ((points f h).symm z)) y
  simpa only [Homeomorph.apply_symm_apply] using (regAt_id (k := .hol) (x := y))

end Analytic
end AtlasReduction

namespace LiftGerm
variable {A B P : Type} [TopologicalSpace A] [Plots A] [TopologicalSpace B] [Plots B]
  [TopologicalSpace P] [Plots P]

/-- Transport along an injective holomorphic map of point spaces. Injectivity
suffices to keep the actual fibres discrete. -/
def pullbackInj (f : A → B) (hf : ∀ x, HolAt f x) (hi : Function.Injective f)
    (x : A) (L : LiftGerm P (f x)) : LiftGerm P x := by
  let O := f ⁻¹' L.dom
  let t : O → L.dom := fun z ↦ ⟨f z.val, z.property⟩
  have ht (z : O) : HolAt t z := regAt_subtype.mpr ((hf z.val).comp regAt_subtype_val)
  have ct : Continuous t := continuous_iff_continuousAt.mpr fun z ↦ (ht z).continuousAt
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hf z).continuousAt
  refine ⟨O, L.isOpen.preimage cf, L.mem, L.val ∘ t, fun z ↦ (L.hol _).comp (ht z), ?_⟩
  intro p
  exact (L.discrete p).preimage (f := t) ct.continuousOn
    (fun _ _ e ↦ Subtype.ext (hi (congrArg Subtype.val e)))

theorem extend_pullbackInj (f : A → B) (hf : ∀ x, HolAt f x) (hi : Function.Injective f)
    (x : A) (L : LiftGerm P (f x)) :
    (pullbackInj f hf hi x L).extend = L.extend ∘ f := by
  funext y
  by_cases h : f y ∈ L.dom
  · rw [Function.comp_apply, L.extend_eq h, (pullbackInj f hf hi x L).extend_eq h]
    rfl
  · have h' : y ∉ (pullbackInj f hf hi x L).dom := h
    simp only [Function.comp_apply, extend, dite_eq_right h', dite_eq_right h]
    rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {X Y : SchFT ℂ}

/-- Test in a smooth chart on a branch of the source. Its image can lie
entirely in the singular locus of the target. -/
theorem branchHorizontal_pullbackInj (f : X.ratPt → Y.ratPt) (hf : ∀ x, HolAt f x)
    (hi : Function.Injective f) (x : X.ratPt) (L : LiftGerm (Flag M) (f x))
    (hh : L.BranchHorizontal) : (pullbackInj f hf hi x L).BranchHorizontal := by
  intro Z _ i j y hy hs
  obtain ⟨c, hc⟩ := hs.exists_anChart (x := y)
  refine ⟨_, c, hc, ?_⟩
  rw [extend_pullbackInj]
  have hφ : HolAt (f ∘ j ∘ c.symm) (c y) :=
    (hf _).comp ((i.regAt_an rfl _).comp (c.symm_regAt (c.map_source hc)))
  apply L.horizontal_plot_of_branches hh hφ
  simpa only [Function.comp_apply, c.left_inv hc] using (show f (j y) ∈ L.dom from hy)

end LiftGerm

namespace ComplexAtlas
open AtlasReduction
variable {S : Scheme.{0}} {D : Atlas S} (J : ComplexAtlas D)

/-- Canonical reduced complex presentation, with no reducedness assumption on `D`. -/
def reduced : ComplexAtlas (atlas D) where
  base := ι D.U ≫ J.base
  compat := by
    change redMap D.s ≫ ι D.U ≫ J.base = redMap D.t ≫ ι D.U ≫ J.base
    rw [redMap_ι_assoc, redMap_ι_assoc, J.compat]
  objFT := by
    have : IsSFT J.base := J.objFT
    have : IsSFT (ι D.U) := {}
    infer_instance
  arrFT := by
    change IsSFT (redMap D.s ≫ ι D.U ≫ J.base)
    rw [redMap_ι_assoc]
    have : IsSFT (D.s ≫ J.base) := J.arrFT
    have : IsSFT (ι D.R) := {}
    infer_instance

abbrev reductionObj : J.reduced.obj ⟶ J.obj := ⟨ι D.U, rfl⟩
abbrev reductionArr : J.reduced.arr ⟶ J.arr := ⟨ι D.R, (redMap_ι_assoc D.s J.base).symm⟩

theorem reduction_src : J.reductionArr ≫ J.src = J.reduced.src ≫ J.reductionObj :=
  SFT.Hom.ext (redMap_ι D.s).symm

theorem reduction_tgt : J.reductionArr ≫ J.tgt = J.reduced.tgt ≫ J.reductionObj :=
  SFT.Hom.ext (redMap_ι D.t).symm

theorem reduced_obj_isReduced : AlgebraicGeometry.IsReduced J.reduced.obj.X := by
  change AlgebraicGeometry.IsReduced (red D.U)
  infer_instance

theorem reduced_arr_isReduced : AlgebraicGeometry.IsReduced J.reduced.arr.X := by
  change AlgebraicGeometry.IsReduced (red D.R)
  infer_instance

/-- Forward maps are literally induced by the two closed immersions. -/
def objPoints : J.reduced.obj.ratPt ≃ₜ J.obj.ratPt :=
  AtlasReduction.points J.reductionObj (range_ι D.U)
def arrPoints : J.reduced.arr.ratPt ≃ₜ J.arr.ratPt :=
  AtlasReduction.points J.reductionArr (range_ι D.R)

theorem hol_objPoints (x : J.reduced.obj.ratPt) : HolAt J.objPoints x :=
  J.reductionObj.regAt_pt x

theorem hol_arrPoints (r : J.reduced.arr.ratPt) : HolAt J.arrPoints r :=
  J.reductionArr.regAt_pt r

theorem hol_objPoints_symm (x : J.obj.ratPt) : HolAt J.objPoints.symm x :=
  hol_points_symm J.reductionObj (range_ι D.U) x

theorem hol_arrPoints_symm (r : J.arr.ratPt) : HolAt J.arrPoints.symm r :=
  hol_points_symm J.reductionArr (range_ι D.R) r

theorem objPoints_source (r : J.reduced.arr.ratPt) :
    J.objPoints (J.reduced.source r) = J.source (J.arrPoints r) :=
  congrArg (fun k : J.reduced.arr ⟶ J.obj ↦ k.pt r) J.reduction_src.symm

theorem objPoints_target (r : J.reduced.arr.ratPt) :
    J.objPoints (J.reduced.target r) = J.target (J.arrPoints r) :=
  congrArg (fun k : J.reduced.arr ⟶ J.obj ↦ k.pt r) J.reduction_tgt.symm

theorem reduced_source (r : J.arr.ratPt) :
    J.reduced.source (J.arrPoints.symm r) = J.objPoints.symm (J.source r) := by
  apply J.objPoints.injective
  rw [objPoints_source, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem reduced_target (r : J.arr.ratPt) :
    J.reduced.target (J.arrPoints.symm r) = J.objPoints.symm (J.target r) := by
  apply J.objPoints.injective
  rw [objPoints_target, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

variable {G P : Type} [Group G] [TopologicalSpace P] [Plots P]

/-- The representative at `x` is the given one at its unique reduced point. -/
def liftReduced (L : ∀ y : J.reduced.obj.ratPt, LiftGerm P y) (x : J.obj.ratPt) : LiftGerm P x :=
  LiftGerm.pullbackInj J.objPoints.symm J.hol_objPoints_symm J.objPoints.symm.injective x (L _)

theorem liftReduced_extend (L : ∀ y : J.reduced.obj.ratPt, LiftGerm P y) (x : J.obj.ratPt) :
    (J.liftReduced L x).extend = (L (J.objPoints.symm x)).extend ∘ J.objPoints.symm :=
  LiftGerm.extend_pullbackInj ..

theorem germOrbits_liftReduced [MulAction G P] {L : ∀ y : J.reduced.obj.ratPt, LiftGerm P y}
    (orb : J.reduced.GermOrbits G L) : J.GermOrbits G (J.liftReduced L) := by
  intro i j r hi hj
  have h := orb (J.objPoints.symm i) (J.objPoints.symm j) (J.arrPoints.symm r)
  rw [J.reduced_source, J.reduced_target] at h
  exact h hi hj

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} [MulAction G (Flag M)]

theorem branchHorizontal_liftReduced {L : ∀ y : J.reduced.obj.ratPt, LiftGerm (Flag M) y}
    (hh : ∀ y, (L y).BranchHorizontal) (x : J.obj.ratPt) :
    (J.liftReduced L x).BranchHorizontal :=
  LiftGerm.branchHorizontal_pullbackInj (X := J.obj) (Y := J.reduced.obj)
    J.objPoints.symm J.hol_objPoints_symm J.objPoints.symm.injective x (L _) (hh _)

/-- Definition 1.2 on the reduced atlas supplies the original atlas inputs. -/
theorem germs_of_reduced_presentation (R : J.reduced.GermPresentation G M) :
    ∃ L : ∀ x : J.obj.ratPt, LiftGerm (Flag M) x,
      J.GermOrbits G L ∧ ∀ x, (L x).BranchHorizontal := by
  obtain ⟨L, orb, hh⟩ := J.reduced.germs_of_presentation R
  exact ⟨J.liftReduced L, J.germOrbits_liftReduced orb, J.branchHorizontal_liftReduced hh⟩

/-- Direct entry point for arbitrary-index analytic covers on the reduction,
with representatives defined only on their respective open sets. -/
theorem germs_of_reduced_open_cover {ι : Type*} (A : ι → Set J.reduced.obj.ratPt)
    (q : ∀ i, A i → Flag M) (ho : ∀ i, IsOpen (A i)) (cover : ∀ x, ∃ i, x ∈ A i)
    (hol : ∀ i y, HolAt (q i) y) (disc : ∀ i p, IsDiscrete (q i ⁻¹' {p}))
    (hor : ∀ i, BranchTransverse (Y := J.reduced.obj) (A i) (q i))
    (orb : J.reduced.ArrowOrbits G A q) :
    ∃ L : ∀ x : J.obj.ratPt, LiftGerm (Flag M) x,
      J.GermOrbits G L ∧ ∀ x, (L x).BranchHorizontal := by
  obtain ⟨L, hL, hh⟩ := J.reduced.germs_of_open_cover A q ho cover hol disc hor orb
  exact ⟨J.liftReduced L, J.germOrbits_liftReduced hL, J.branchHorizontal_liftReduced hh⟩

/-- Reduction changes neither existence of the family nor any of the arrow
conditions. In the reverse direction we restrict the original germs along
the closed immersions of the reductions. -/
theorem reduced_germs_iff :
    (∃ L : ∀ x : J.reduced.obj.ratPt, LiftGerm (Flag M) x,
      J.reduced.GermOrbits G L ∧ ∀ x, (L x).BranchHorizontal) ↔
    ∃ L : ∀ x : J.obj.ratPt, LiftGerm (Flag M) x,
      J.GermOrbits G L ∧ ∀ x, (L x).BranchHorizontal := by
  constructor
  · rintro ⟨L, orb, hh⟩
    exact ⟨J.liftReduced L, J.germOrbits_liftReduced orb, J.branchHorizontal_liftReduced hh⟩
  · rintro ⟨L, orb, hh⟩
    let K := fun x ↦ LiftGerm.pullbackInj J.objPoints J.hol_objPoints J.objPoints.injective x
      (L (J.objPoints x))
    refine ⟨K, ?_, fun x ↦ LiftGerm.branchHorizontal_pullbackInj
      (X := J.reduced.obj) (Y := J.obj) J.objPoints J.hol_objPoints J.objPoints.injective
      x (L _) (hh _)⟩
    intro i j r hi hj
    have h := orb (J.objPoints i) (J.objPoints j) (J.arrPoints r)
    rw [← J.objPoints_source, ← J.objPoints_target] at h
    exact h hi hj

/-- The small-index presentation in Definition 1.2 may be given on either atlas. -/
theorem reduced_presentation_iff :
    Nonempty (GermPresentation.{0} J.reduced G M) ↔ Nonempty (GermPresentation.{0} J G M) := by
  rw [J.reduced.nonempty_germPresentation_iff, J.nonempty_germPresentation_iff]
  exact J.reduced_germs_iff

end ComplexAtlas
end Positive.PathGeneration

#print axioms Positive.PathGeneration.AtlasReduction.square
#print axioms Positive.PathGeneration.AtlasReduction.relation_square
#print axioms Positive.PathGeneration.AtlasReduction.groupoid
#print axioms Positive.PathGeneration.ComplexAtlas.reduced
#print axioms Positive.PathGeneration.ComplexAtlas.hol_objPoints_symm
#print axioms Positive.PathGeneration.ComplexAtlas.hol_arrPoints_symm
#print axioms Positive.PathGeneration.ComplexAtlas.liftReduced_extend
#print axioms Positive.PathGeneration.ComplexAtlas.germs_of_reduced_open_cover
#print axioms Positive.PathGeneration.LiftGerm.branchHorizontal_pullbackInj
#print axioms Positive.PathGeneration.ComplexAtlas.germOrbits_liftReduced
#print axioms Positive.PathGeneration.ComplexAtlas.branchHorizontal_liftReduced
#print axioms Positive.PathGeneration.ComplexAtlas.germs_of_reduced_presentation
#print axioms Positive.PathGeneration.ComplexAtlas.reduced_germs_iff
#print axioms Positive.PathGeneration.ComplexAtlas.reduced_presentation_iff
end
