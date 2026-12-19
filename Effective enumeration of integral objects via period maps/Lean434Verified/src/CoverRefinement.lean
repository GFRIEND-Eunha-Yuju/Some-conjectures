import MixedEnumeration
import CechSheaf

/-!
# Geometric refinement of single-cover descent data

For a triangle `g ≫ f = t`, pull the chart and its arrows back along `g`.
The overlap isomorphism is constructed on the new double intersection from
its projection to the original atlas. No section of the refinement is needed.
The second projection gives the natural gluing isomorphism. Descent of frames
preserves row incidence for arbitrary batches, hence the simultaneous row
equivalences commute strictly with the induced maps on isomorphism classes.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open Bridge434.Cech.BaseChange Bridge434.Cech.EtaleGlue
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

namespace Bridge434.Cech.EtaleGlue
variable {S X Y Z A B C W : Scheme.{0}} {D : Atlas S} {f : X ⟶ S} {t : Y ⟶ S} {u : Z ⟶ S}
  {p : A ⟶ X} {l : Datum (D.baseChange f) p} {v : OverlapIso l}
  {b : B ⟶ Y} {d : Datum (D.baseChange t) b} {a : C ⟶ Y} {e : Datum (D.baseChange t) a}

/-- A chart over another base mapping to the chart of `v`, with its transport
computed by `v` on the two images. The two legs of a refined overlap give such charts. -/
structure ChartOf (v : OverlapIso l) (d : Datum (D.baseChange t) b) where
  proj : B ⟶ A
  triangle : proj ≫ p ≫ f = b ≫ t
  objects : d.obj ≫ uMap t D = proj ≫ l.obj ≫ uMap f D
  arrows : ∀ {T : Scheme.{0}} (x y : T ⟶ B) (k : x ≫ b = y ≫ b),
    d.transport x y k ≫ rMap t D = transition v (x ≫ proj) (y ≫ proj)
      (by simp only [Category.assoc, triangle]; exact over_base t k)

namespace ChartOf

def original [GroupoidLaws D] (c : Cocycle v) : ChartOf v l where
  proj := 𝟙 A
  triangle := Category.id_comp _
  objects := (Category.id_comp _).symm
  arrows x y k := by simpa only [Category.comp_id] using (transition_local v c x y k).symm

/-- Successive geometric changes of chart just precompose the projection. -/
def pull (i : ChartOf v d) (k : Z ⟶ Y) (h : k ≫ t = u) : ChartOf v (along d k h) where
  proj := pullback.snd k b ≫ i.proj
  triangle := by rw [Category.assoc, i.triangle, ← pullback.condition_assoc, h]
  objects := by rw [along_obj, i.objects, Category.assoc]
  arrows x y w := by rw [along_transport, i.arrows]; simp only [Category.assoc]

variable (i : ChartOf v d) (j : ChartOf v e)

theorem same_image (x : W ⟶ B) (y : W ⟶ C) (k : x ≫ b = y ≫ a) :
    (x ≫ i.proj) ≫ p ≫ f = (y ≫ j.proj) ≫ p ≫ f := by
  rw [Category.assoc, Category.assoc, i.triangle, j.triangle]
  exact over_base t k

/-- Lift the original transition to the arrow scheme over the common base point. -/
def lifted : pullback b a ⟶ (D.baseChange t).R :=
  pullback.lift (pullback.fst b a ≫ b)
    (transition v (pullback.fst b a ≫ i.proj) (pullback.snd b a ≫ j.proj)
      (i.same_image j _ _ pullback.condition)) (by
        rw [← Category.assoc _ D.s, transition_s, Category.assoc _ i.proj, ← i.objects]
        have hu : uMap t D ≫ D.p = (D.baseChange t).p ≫ t := pullback.condition.symm
        simp only [Category.assoc, hu]
        rw [← Category.assoc d.obj, d.over])

theorem lifted_base : i.lifted j ≫ rBase t D = pullback.fst b a ≫ b := pullback.lift_fst ..

theorem lifted_map : i.lifted j ≫ rMap t D =
    transition v (pullback.fst b a ≫ i.proj) (pullback.snd b a ≫ j.proj)
      (i.same_image j _ _ pullback.condition) := pullback.lift_snd ..

/-- Arrows between charts are obtained from the original overlap, including on
non-diagonal pairs. Their naturality is the triple intersection identity twice. -/
def cross (c : Cocycle v) : CrossIso d e where
  arrow := i.lifted j
  source := by
    apply obj_ext t D
    · rw [Category.assoc, s_base, lifted_base, Category.assoc, d.over]
    · rw [Category.assoc, s_map, ← Category.assoc, lifted_map, transition_s,
        Category.assoc, Category.assoc, i.objects]
  target := by
    apply obj_ext t D
    · rw [Category.assoc, t_base, lifted_base, Category.assoc, e.over, pullback.condition]
    · rw [Category.assoc, t_map, ← Category.assoc, lifted_map, transition_t,
        Category.assoc, Category.assoc, j.objects]
  natural x y k := by
    unfold CrossSquare CrossLeft CrossRight
    apply arrow_ext t D
    · rw [join_base, join_base, Category.assoc, lifted_base, ← s_base,
        Datum.transport_s_assoc, Category.assoc, d.over]
    · simp only [join_map, i.arrows, j.arrows, Category.assoc, lifted_map, pre_transition]
      exact (c _ _ _ _ _).trans (c _ _ _ _ _).symm

theorem projected_cross (c : Cocycle v) (x : W ⟶ B) (y : W ⟶ C) (k : x ≫ b = y ≫ a) :
    projected (i.cross j c) x y k = transition v (x ≫ i.proj) (y ≫ j.proj)
      (i.same_image j x y k) := by
  simp only [projected, CrossIso.eval, cross, Category.assoc, lifted_map, pre_transition,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc]

end ChartOf

/-- The actual overlap arrow on the new cover, built on its two iterated charts. -/
def refineOverlap [GroupoidLaws D] (c : Cocycle v) (g : Y ⟶ X) (h : g ≫ f = t) :
    OverlapIso (along l g h) :=
  let i := (ChartOf.original c).pull g h
  (i.pull (p1 t) (show p1 t ≫ t = base t from rfl)).cross
    (i.pull (p2 t) (show p2 t ≫ t = base t from (p1_base t).symm)) c

theorem refine_base (g : Y ⟶ X) (h : g ≫ f = t) (p : A ⟶ X) :
    pullback.snd g p ≫ p ≫ f = pullback.fst g p ≫ t := by
  rw [← pullback.condition_assoc, h]

theorem refine_pair (g : Y ⟶ X) (h : g ≫ f = t) (x y : W ⟶ pullback g p)
    (k : x ≫ pullback.fst g p ≫ t = y ≫ pullback.fst g p ≫ t) :
    (x ≫ pullback.snd g p) ≫ p ≫ f = (y ≫ pullback.snd g p) ≫ p ≫ f := by
  simp only [Category.assoc, refine_base g h, k]

variable [GroupoidLaws D]

/-- Formula on arbitrary pairs of lifts, including points with different images in `Y`. -/
theorem transition_refine (c : Cocycle v) (g : Y ⟶ X) (h : g ≫ f = t)
    (x y : W ⟶ pullback g p) (k : x ≫ pullback.fst g p ≫ t = y ≫ pullback.fst g p ≫ t) :
    transition (refineOverlap c g h) x y k =
      transition v (x ≫ pullback.snd g p) (y ≫ pullback.snd g p) (refine_pair g h x y k) := by
  change projected (refineOverlap c g h) _ _ (chart_eq x y k) = _
  simp only [refineOverlap, ChartOf.projected_cross, ChartOf.pull, ChartOf.original, chart₁,
    chart₂, Category.comp_id, pullback.lift_snd_assoc]

theorem cocycle_refine (c : Cocycle v) (g : Y ⟶ X) (h : g ≫ f = t) :
    Cocycle (refineOverlap c g h) := by
  intro T x y z k k'
  simp only [transition_refine]
  exact c _ _ _ _ _

variable {q : B ⟶ X} {o : C ⟶ X} {m : Datum (D.baseChange f) q}
  {n : Datum (D.baseChange f) o} {w : OverlapIso m}

theorem Commutes.refine {r : CrossIso l m} (hr : Commutes v w r) (cv : Cocycle v)
    (cw : Cocycle w) (g : Y ⟶ X) (h : g ≫ f = t) :
    Commutes (refineOverlap cv g h) (refineOverlap cw g h) (mapAlong r g h) := by
  intro T x x' y y' k k' j
  simp only [transition_refine, projected_mapAlong]
  exact hr _ _ _ _ (CrossIso.forget_condition g x y k)
    (CrossIso.forget_condition g x' y' k') (refine_pair g h x x' j)

omit [GroupoidLaws D] in
theorem mapAlong_refl (l : Datum (D.baseChange f) p) (g : Y ⟶ X) (h : g ≫ f = t) :
    mapAlong (CrossIso.refl l) g h = CrossIso.refl (along l g h) := by
  apply CrossIso.eval_ext
  intro T x y k
  apply arrow_ext t D
  · simp only [← s_base, ← Category.assoc, CrossIso.eval_s]
  · change projected _ x y k = _
    rw [projected_mapAlong, projected, CrossIso.eval_refl, CrossIso.eval_refl, along_transport]

theorem mapAlong_comp [Etale q] [Surjective q] (r : CrossIso l m) (s : CrossIso m n)
    (g : Y ⟶ X) (h : g ≫ f = t) :
    mapAlong (r.comp s) g h = (mapAlong r g h).comp (mapAlong s g h) := by
  apply CrossIso.eval_ext_of_lift (pullback.fst g q)
  intro T x y z k j
  apply arrow_ext t D
  · simp only [← s_base, ← Category.assoc, CrossIso.eval_s]
  · refine Eq.trans ?_ (projected_comp (mapAlong r g h) (mapAlong s g h) x y z k j).symm
    change projected (mapAlong (r.comp s) g h) x z (k.trans j) = _
    simp only [projected_mapAlong]
    exact projected_comp r s _ _ _ (CrossIso.forget_condition g x y k)
      (CrossIso.forget_condition g y z j)

end Bridge434.Cech.EtaleGlue

namespace Positive.Output.Descent
variable {S X Y Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {f : X ⟶ S} {t : Y ⟶ S} {u : Z ⟶ S}

/-- On objects, keep the geometric pullback of the given local presentation. -/
def CoverData.refine (P : CoverData D f) (g : Y ⟶ X) (h : g ≫ f = t) : CoverData D t where
  L := ⟨pullback g P.L.p, pullback.fst g P.L.p, along P.L.datum g h⟩
  v := refineOverlap P.c g h
  c := cocycle_refine P.c g h

/-- The comparison along a refinement. Even the map `g` need not be surjective. -/
def refinementFunctor (D : Atlas S) [GroupoidLaws D] (g : Y ⟶ X) (h : g ≫ f = t) :
    CoverData D f ⥤ CoverData D t where
  obj P := P.refine g h
  map {P Q} r := ⟨mapAlong r.val g h, Commutes.refine r.property P.c Q.c g h⟩
  map_id P := Subtype.ext (mapAlong_refl P.L.datum g h)
  map_comp r s := Subtype.ext (mapAlong_comp r.val s.val g h)

end Positive.Output.Descent

namespace Bridge434.Cech
variable {S X Y A B C W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]

/-- A single pair of test points suffices if their common base map is an étale
surjection. This allows both entries of a square to be tested on the same chart. -/
theorem CrossIso.ext_joint {a : A ⟶ S} {b : B ⟶ S} {d : Datum D a} {e : Datum D b}
    {r s : CrossIso d e} (q : C ⟶ S) [Etale q] [Surjective q]
    (i : C ⟶ A) (j : C ⟶ B) (hi : i ≫ a = q) (hj : j ≫ b = q)
    (h : r.eval i j (hi.trans hj.symm) = s.eval i j (hi.trans hj.symm)) : r = s := by
  apply CrossIso.eval_ext_of_lift q
  intro T x y z k m
  have l : x ≫ a = (y ≫ i) ≫ a := by rw [Category.assoc, hi, k]
  have w : (y ≫ i) ≫ a = (y ≫ j) ≫ b := by simp only [Category.assoc, hi, hj]
  have hy := congrArg (y ≫ ·) h
  simp only [CrossIso.pre_eval] at hy
  let v := e.transport z (y ≫ j) ((k.trans m).symm.trans (l.trans w))
  refine (join_divide (D := D) (r.eval x z (k.trans m)) v (by simp [v])).symm.trans ?_
  refine Eq.trans ?_ (join_divide (D := D) (s.eval x z (k.trans m)) v (by simp [v]))
  apply Atlas.divide_congr (D := D) _ rfl
  refine (r.square x _ z _ (k.trans m) w l).symm.trans ?_
  exact (Datum.join_congr (D := D) (h' := by simp) rfl hy).trans (s.square x _ z _ (k.trans m) w l)

namespace EtaleGlue
variable {f : X ⟶ S} {t : Y ⟶ S} {p : A ⟶ X} {q : B ⟶ X}
  {l : Datum (D.baseChange f) p} {m : Datum (D.baseChange f) q}
  {v : OverlapIso l} {w : OverlapIso m}

/-- The second projection of the new chart induces the comparison on glued data. -/
def refineGlued (c : Cocycle v) (g : Y ⟶ X) (h : g ≫ f = t) :
    CrossIso (glue v c) (glue (refineOverlap c g h) (cocycle_refine c g h)) := by
  refine refinement _ _ (pullback.snd g p) (refine_base g h p) (along_obj l g h).symm ?_
  intro T x y k
  rw [glue_transport, glue_transport, transition_refine]

theorem refineGlued_eval (c : Cocycle v) (g : Y ⟶ X) (h : g ≫ f = t) (x : W ⟶ A)
    (y : W ⟶ pullback g p) (k : x ≫ p ≫ f = y ≫ pullback.fst g p ≫ t) :
    (refineGlued c g h).eval x y k = transition v x (y ≫ pullback.snd g p)
      (by rw [Category.assoc, refine_base g h, k]) := by
  simp only [refineGlued, refinement, CrossIso.eval, pre_transition, glue_transport,
    pullback.lift_fst, pullback.lift_snd_assoc]

/-- A glued arrow agrees with the original one whenever the lifts have the same
`X`-coordinate. This computes the preimage in the definition of `gluingFunctor`. -/
theorem eval_of_comparison [Etale f] [Surjective f] [Etale p] [Surjective p]
    [Etale q] [Surjective q] (cv : Cocycle v) (cw : Cocycle w) (r : CrossIso l m)
    (s : CrossIso (glue v cv) (glue w cw))
    (hs : (s.baseChange f).comp (comparison w cw) = (comparison v cv).comp r)
    (x : W ⟶ A) (y : W ⟶ B) (k : x ≫ p = y ≫ q) :
    s.eval x y (over_base f k) = projected r x y k := by
  let i := x ≫ graph f p
  let j := y ≫ graph f q
  have hi : i ≫ pullback.fst f (p ≫ f) = x ≫ p := by simp only [i, graph, Category.assoc,
    pullback.lift_fst]
  have hj : j ≫ pullback.fst f (q ≫ f) = y ≫ q := by simp only [j, graph, Category.assoc,
    pullback.lift_fst]
  have H := (projected_comp (s.baseChange f) (comparison w cw) i j y
    (hi.trans (k.trans hj.symm)) hj).symm.trans
      ((congrArg (fun a ↦ projected a i y (hi.trans k)) hs).trans
        (projected_comp (comparison v cv) r i x y hi k))
  simp only [projected_comparison] at H
  simp only [projected, CrossIso.eval_baseChange_map, i, j, graph, Category.assoc,
    pullback.lift_snd, Category.comp_id, transition_refl v cv, transition_refl w cw] at H
  refine (GroupoidLaws.right (D := D) (s.eval x y (over_base f k))).symm.trans ?_
  refine Eq.trans ?_ (GroupoidLaws.left (D := D) (projected r x y k))
  refine Eq.trans ?_ (H.trans ?_)
  · apply Datum.join_congr (D := D) rfl
    rw [← Category.assoc, CrossIso.eval_t, Category.assoc]; rfl
  · apply Datum.join_congr (D := D) _ rfl
    rw [← Category.assoc (projected r x y k), projected_s, Category.assoc, Category.assoc]

end EtaleGlue
end Bridge434.Cech

namespace Positive.Output.Descent
variable {S X Y W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {f : X ⟶ S} {t : Y ⟶ S} [Etale f] [Surjective f]

theorem gluingFunctor_eval {P Q : CoverData D f} (r : P ⟶ Q)
    (x : W ⟶ P.L.V) (y : W ⟶ Q.L.V) (k : x ≫ P.L.p = y ≫ Q.L.p) :
    CrossIso.eval ((gluingFunctor D f).map r) x y (over_base f k) = projected r.val x y k := by
  exact eval_of_comparison P.c Q.c r.val ((gluingFunctor D f).map r)
    (congrArg Subtype.val ((stackEquivalence D f).counitIso.hom.naturality r)) x y k

variable [Etale t] [Surjective t] (g : Y ⟶ X) (h : g ≫ f = t)

/-- The component is represented by transport along the second projection. -/
def CoverData.refineGluingIso (P : CoverData D f) : (gluingFunctor D f).obj P ≅
    (gluingFunctor D t).obj (P.refine g h) :=
  crossIsoEquivIso _ _ (refineGlued P.c g h)

private theorem refine_square {P Q : CoverData D f} (r : P ⟶ Q)
    (x : W ⟶ pullback g P.L.p) (y : W ⟶ pullback g Q.L.p)
    (k : x ≫ pullback.fst g P.L.p = y ≫ pullback.fst g Q.L.p) :
    let i := x ≫ pullback.snd g P.L.p
    let j := y ≫ pullback.snd g Q.L.p
    let hi : i ≫ P.L.p ≫ f = x ≫ pullback.fst g P.L.p ≫ t := by
      rw [Category.assoc, refine_base g h]
    let hj : j ≫ Q.L.p ≫ f = y ≫ pullback.fst g Q.L.p ≫ t := by
      rw [Category.assoc, refine_base g h]
    let w := hi.trans (over_base t k)
    D.join (CrossIso.eval ((gluingFunctor D f).map r) i j (w.trans hj.symm))
      ((refineGlued Q.c g h).eval j y hj) (by simp; rfl) =
    D.join ((refineGlued P.c g h).eval i x hi)
      (CrossIso.eval ((gluingFunctor D t).map ((refinementFunctor D g h).map r)) x y
        (over_base t k)) (by simp; rfl) := by
  dsimp only
  have H := gluingFunctor_eval ((refinementFunctor D g h).map r) x y k
  have he := (gluingFunctor_eval r _ _ (CrossIso.forget_condition g x y k)).trans
    ((projected_mapAlong r.val g h x y k).symm.trans H.symm)
  simp only [refineGlued_eval, transition_refl P.v P.c, transition_refl Q.v Q.c]
  refine Eq.trans ?_ ((GroupoidLaws.right (D := D) _).trans (he.trans
    ((GroupoidLaws.left (D := D) _).symm.trans ?_)))
  · apply Datum.join_congr (D := D) rfl
    rw [← Category.assoc _ D.t, CrossIso.eval_t, Category.assoc]; rfl
  · apply Datum.join_congr (D := D) _ rfl
    rw [← Category.assoc _ D.s, CrossIso.eval_s, Category.assoc]
    change x ≫ (along P.L.datum g h).obj ≫ uMap t D ≫ D.unit = _
    rw [← Category.assoc _ (uMap t D), along_obj, Category.assoc, Category.assoc, Category.assoc]

/-- Gluing commutes naturally with the geometric pullback on descent data. -/
def refinementGluingIso (D : Atlas S) [GroupoidLaws D] (g : Y ⟶ X) (h : g ≫ f = t) :
    gluingFunctor D f ≅ refinementFunctor D g h ⋙ gluingFunctor D t := by
  refine NatIso.ofComponents (fun P ↦ P.refineGluingIso g h) ?_
  intro P Q r
  let a := pullback.fst g P.L.p
  let b := pullback.fst g Q.L.p
  let x := pullback.fst a b
  let y := pullback.snd a b
  have k : x ≫ a = y ≫ b := pullback.condition
  have hi : (x ≫ pullback.snd g P.L.p) ≫ P.L.p ≫ f = x ≫ a ≫ t := by
    rw [Category.assoc, refine_base g h]
  have hj : (y ≫ pullback.snd g Q.L.p) ≫ Q.L.p ≫ f = y ≫ b ≫ t := by
    rw [Category.assoc, refine_base g h]
  have w := hi.trans (over_base t k)
  let s : CrossIso (glue P.v P.c) (glue Q.v Q.c) := (gluingFunctor D f).map r
  let s' : CrossIso (glue _ (cocycle_refine P.c g h)) (glue _ (cocycle_refine Q.c g h)) :=
    (gluingFunctor D t).map ((refinementFunctor D g h).map r)
  change s.comp (refineGlued Q.c g h) = (refineGlued P.c g h).comp s'
  apply CrossIso.ext_joint (x ≫ a ≫ t) (x ≫ pullback.snd g P.L.p) y hi (over_base t k).symm
  exact (s.eval_comp (refineGlued Q.c g h) _ _ _ (w.trans hj.symm) hj).trans
    ((refine_square g h r x y k).trans
      ((refineGlued P.c g h).eval_comp s' _ _ _ hi (over_base t k)).symm)

/-- The geometric construction agrees with gluing followed by canonical comparison. -/
def refinementComparisonIso (D : Atlas S) [GroupoidLaws D] (g : Y ⟶ X) (h : g ≫ f = t) :
    gluingFunctor D f ⋙ comparisonFunctor D t ≅ refinementFunctor D g h :=
  Functor.isoWhiskerRight (refinementGluingIso D g h) (comparisonFunctor D t) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (refinementFunctor D g h) (stackEquivalence D t).counitIso ≪≫
    (refinementFunctor D g h).rightUnitor

/-- The forward functor of this equivalence is geometric refinement itself. -/
def refinementEquivalence (D : Atlas S) [GroupoidLaws D] (g : Y ⟶ X) (h : g ≫ f = t) :
    CoverData D f ≌ CoverData D t :=
  ((stackEquivalence D f).symm.trans (stackEquivalence D t)).changeFunctor
    (refinementComparisonIso D g h)

instance refinementFunctor_isEquivalence : (refinementFunctor D g h).IsEquivalence :=
  (refinementEquivalence D g h).isEquivalence_functor

/-- Refining twice and along the composite give naturally isomorphic data. -/
def refinementCompIso {Z : Scheme.{0}} {u : Z ⟶ S} [Etale u] [Surjective u]
    (D : Atlas S) [GroupoidLaws D] (g : Y ⟶ X) (h : g ≫ f = t) (k : Z ⟶ Y) (j : k ≫ t = u) :
    refinementFunctor D g h ⋙ refinementFunctor D k j ≅
      refinementFunctor D (k ≫ g) (show (k ≫ g) ≫ f = u by rw [Category.assoc, h, j]) :=
  Functor.isoWhiskerLeft (refinementFunctor D g h) (refinementComparisonIso D k j).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (refinementGluingIso D g h).symm (comparisonFunctor D u) ≪≫
    refinementComparisonIso D (k ≫ g) (show (k ≫ g) ≫ f = u by rw [Category.assoc, h, j])

/-- The identity refinement acts by the identity up to natural isomorphism. -/
def refinementIdIso (D : Atlas S) [GroupoidLaws D] (f : X ⟶ S) [Etale f] [Surjective f] :
    refinementFunctor D (𝟙 X) (Category.id_comp f) ≅ 𝟭 (CoverData D f) :=
  (refinementComparisonIso D (𝟙 X) (Category.id_comp f)).symm ≪≫ (stackEquivalence D f).counitIso

end Positive.Output.Descent

/-! ## Descent of frames on the common chart -/

namespace Bridge434.Cech
variable {S A B T V : Scheme.{0}} {D : Atlas S} {a : A ⟶ S} {b : B ⟶ S}
  {d : Datum D a} {e : Datum D b} {c : T ⟶ S}

namespace CommonChart
variable (F : (commonDatum e a).Frame c)

/-- Use the tautological lift to `A` after pulling `T` back along `a`. -/
def pairLift (g : V ⟶ pullback c a) (x : V ⟶ B) (h : g ≫ pullback.fst c a ≫ c = x ≫ b) :
    V ⟶ pullback a b :=
  pullback.lift (g ≫ pullback.snd c a) x (by rw [Category.assoc, ← pullback.condition, h])

theorem pairLift_over (g : V ⟶ pullback c a) (x : V ⟶ B)
    (h : g ≫ pullback.fst c a ≫ c = x ≫ b) :
    (g ≫ pullback.fst c a) ≫ c = pairLift g x h ≫ pullback.fst a b ≫ a := by
  rw [pairLift, pullback.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition]

def localFrame : e.Frame (pullback.fst c a ≫ c) where
  val g x h := F.val _ _ (pairLift_over g x h)
  target g x h := by
    rw [F.target]
    simp only [commonDatum, pairLift, pullback.lift_snd_assoc]
  natural k g x h := by
    rw [F.natural]
    congr 1
    apply pullback.hom_ext <;>
      simp only [pairLift, Category.assoc, pullback.lift_fst, pullback.lift_snd]
  changeLift g x y h j := by
    refine Eq.trans ?_ (F.changeLift _ _ _ (pairLift_over g x h) (pairLift_over g y j))
    apply Datum.join_congr (D := D) rfl
    simp only [commonDatum_transport, pairLift, pullback.lift_snd]

variable [GroupoidLaws D]

theorem matching : (localFrame F).Matching := by
  intro W i j x hi hj h
  let u := pairLift i x hi
  let v := pairLift j x hj
  have hv : (i ≫ pullback.fst c a) ≫ c = v ≫ pullback.fst a b ≫ a := by
    rw [h]; exact pairLift_over j x hj
  have he := F.changeLift _ u v (pairLift_over i x hi) hv
  simp only [commonDatum_transport, u, v, pairLift, pullback.lift_snd, Datum.transport_refl] at he
  dsimp only [localFrame]
  refine Eq.trans ?_ (he.trans (by congr 1))
  refine (GroupoidLaws.right (D := D) _).symm.trans ?_
  apply Datum.join_congr (D := D) rfl
  rw [← Category.assoc, F.target]
  simp only [commonDatum, pairLift, pullback.lift_snd_assoc, Category.assoc]

end CommonChart

variable [GroupoidLaws D] [Etale a] [Surjective a]

/-- Every frame on the common chart comes from one on the second presentation. -/
theorem commonFrame_surjective : Function.Surjective (commonFrame (e := e) (c := c) a) := by
  intro F
  obtain ⟨G, hG, _⟩ := (CommonChart.localFrame F).sheaf (CommonChart.matching F)
  refine ⟨G, Datum.Frame.ext ?_⟩
  intro W g i h
  let k := pullback.lift g (i ≫ pullback.fst a b) (show g ≫ c = (i ≫ pullback.fst a b) ≫ a by
    rw [Category.assoc, h])
  have hk : k ≫ pullback.fst c a = g := pullback.lift_fst ..
  have hu : k ≫ pullback.fst c a ≫ c = (i ≫ pullback.snd a b) ≫ b := by
    rw [← Category.assoc, hk, h, Category.assoc, pullback.condition]
  have hi : CommonChart.pairLift k (i ≫ pullback.snd a b) hu = i := by
    apply pullback.hom_ext <;> simp only [CommonChart.pairLift, k, pullback.lift_fst,
      pullback.lift_snd]
  have he := congrArg (fun H ↦ H.val k (i ≫ pullback.snd a b) hu) hG
  simpa only [CommonChart.localFrame, Datum.Frame.restrict, hk, hi, commonFrame] using he

/-- Transport a frame across a cross-isomorphism without changing the anchor
or any transition over an endomorphism of its test scheme. -/
theorem CrossIso.exists_frame_preserving [Etale b] [Surjective b] (r : CrossIso d e)
    (F : d.Frame c) : ∃ G : e.Frame c, G.anchor = F.anchor ∧
      ∀ (k : T ⟶ T) (hk : k ≫ c = c), G.transition k hk = F.transition k hk := by
  obtain ⟨G, hG⟩ := commonFrame_surjective (transferFrame r F)
  refine ⟨G, (commonFrame_anchor a G).symm.trans ?_, fun k hk ↦
    (commonFrame_transition a G k hk).symm.trans ?_⟩
  · rw [hG, transferFrame_anchor]
  · rw [hG, transferFrame_transition]

end Bridge434.Cech
/-! ## Naturality of the printed rows -/

open NumberField ZeroJoin OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output
open Descent
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {m : ℕ} {L : Fin m → Batch D}

/-- The same field, anchor, twist and gauge witness work on the other presentation.
No correctness or completeness assumption on the list of batches is needed. -/
theorem Represents.of_crossIso {P Q : Descent D} {r : Row L} (hr : Represents L b P r)
    (i : CrossIso P.datum Q.datum) : Represents L b Q r := by
  let _ := (L r.1).nf
  let _ : Algebra K (L r.1).M := (IntermediateField.inclusion (L r.1).h).toRingHom.toAlgebra
  obtain ⟨F, hF, z, hz, hg⟩ := hr
  obtain ⟨G, hG, ht⟩ := i.exists_frame_preserving F
  exact ⟨G, hG.trans hF, z, fun σ ↦ (ht _ (Datum.Frame.galois_over (b := b) σ)).trans (hz σ), hg⟩

variable {X Y : Scheme.{0}} {f : X ⟶ (placeOpen K s).toScheme}
  {t : Y ⟶ (placeOpen K s).toScheme} [Etale f] [Surjective f] [Etale t] [Surjective t]

/-- Row incidence is unchanged by refinement even for arbitrary batches. -/
theorem represents_refinement_iff (g : Y ⟶ X) (h : g ≫ f = t) (P : CoverData D f) (r : Row L) :
    Represents L b ((gluingFunctor D t).obj ((refinementFunctor D g h).obj P)) r ↔
      Represents L b ((gluingFunctor D f).obj P) r := by
  let i := (refinementGluingIso D g h).app P
  exact ⟨fun hr ↦ hr.of_crossIso i.inv, fun hr ↦ hr.of_crossIso i.hom⟩

/-- Any two row equivalences satisfying the published incidence rule give a
strictly commuting square on isomorphism classes, even if chosen independently. -/
theorem refinement_rows (g : Y ⟶ X) (h : g ≫ f = t)
    (e : Skeleton (CoverData D f) ≃ Row L) (e' : Skeleton (CoverData D t) ≃ Row L)
    (he : ∀ P r, e (toSkeleton P) = r ↔ Represents L b ((gluingFunctor D f).obj P) r)
    (he' : ∀ Q r, e' (toSkeleton Q) = r ↔ Represents L b ((gluingFunctor D t).obj Q) r) :
    e' ∘ (refinementFunctor D g h).mapSkeleton.obj = e := by
  funext x
  rw [← toSkeleton_fromSkeleton_obj x, Function.comp_apply, Functor.mapSkeleton_obj_toSkeleton]
  exact (he' _ _).mpr ((represents_refinement_iff g h _ _).mpr ((he _ _).mp rfl))

namespace AllCoverRows
variable (hc : AllCoverRows b L)

/-- The equivalence supplied by the simultaneous enumeration on the given cover. -/
def rowEquiv (f : X ⟶ (placeOpen K s).toScheme) [Etale f] [Surjective f] :
    Skeleton (CoverData D f) ≃ Row L := (hc f).1.choose

theorem naturality (g : Y ⟶ X) (h : g ≫ f = t) :
    hc.rowEquiv t ∘ (refinementFunctor D g h).mapSkeleton.obj = hc.rowEquiv f :=
  refinement_rows g h _ _ (hc f).1.choose_spec (hc t).1.choose_spec

/-- Comparing independently numbered rows across a refinement detects exactly
isomorphism of the refined data with the given data on the finer cover. -/
theorem same_row_iff (g : Y ⟶ X) (h : g ≫ f = t) (P : CoverData D f) (Q : CoverData D t) :
    hc.rowEquiv f (toSkeleton P) = hc.rowEquiv t (toSkeleton Q) ↔
      Nonempty (((refinementFunctor D g h).obj P) ≅ Q) := by
  rw [← hc.naturality g h, Function.comp_apply, Functor.mapSkeleton_obj_toSkeleton,
    (hc.rowEquiv t).injective.eq_iff]
  exact ⟨Quotient.exact, fun ⟨i⟩ ↦ congr_toSkeleton_of_iso i⟩

end AllCoverRows
end Positive.Output
end

#print axioms Bridge434.Cech.EtaleGlue.transition_refine
#print axioms Positive.Output.Descent.refinementFunctor
#print axioms Positive.Output.Descent.refinementGluingIso
#print axioms Positive.Output.Descent.refinementEquivalence
#print axioms Positive.Output.Descent.refinementCompIso
#print axioms Positive.Output.Descent.refinementIdIso
#print axioms Bridge434.Cech.CrossIso.exists_frame_preserving
#print axioms Positive.Output.represents_refinement_iff
#print axioms Positive.Output.refinement_rows
#print axioms Positive.Output.AllCoverRows.naturality
#print axioms Positive.Output.AllCoverRows.same_row_iff
