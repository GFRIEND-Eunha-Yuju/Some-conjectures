import DescentStack

/-!
# The comparison equivalence for a single surjective étale map

The target is defined locally. Its objects consist of a presentation on `X`,
an isomorphism on `X ×[S] X` and the triple overlap equation. Morphisms are
local cross-isomorphisms commuting with the overlap arrows on all test schemes.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open Bridge434.Cech.BaseChange Bridge434.Cech.EtaleGlue
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false

namespace Bridge434.Cech.EtaleGlue
variable {S X Y A B C W V : Scheme.{0}} {D : Atlas S} {f : X ⟶ S}
  {a : A ⟶ S} {b : B ⟶ S} {t : Y ⟶ S}

section Canonical

/-- Identify the iterated chart with the chart for the composite. -/
def chartMap (g : Y ⟶ X) (h : g ≫ f = t) (a : A ⟶ S) :
    pullback g (pullback.fst f a) ⟶ pullback t a := h ▸ (compIso f g a).hom

theorem chartMap_fst (g : Y ⟶ X) (h : g ≫ f = t) (a : A ⟶ S) :
    chartMap g h a ≫ pullback.fst t a = pullback.fst g (pullback.fst f a) := by
  subst t
  exact compIso_fst f g a

theorem chartMap_snd (g : Y ⟶ X) (h : g ≫ f = t) (a : A ⟶ S) :
    chartMap g h a ≫ pullback.snd t a = pullback.snd g (pullback.fst f a) ≫ pullback.snd f a := by
  subst t
  exact compIso_snd f g a

variable (d : Datum D a)

theorem along_pull_obj (g : Y ⟶ X) (h : g ≫ f = t) :
    (along (d.baseChange f) g h).obj = chartMap g h a ≫ (d.baseChange t).obj := by
  subst t
  exact d.baseChange_comp_obj f g

theorem along_pull_transport (g : Y ⟶ X) (h : g ≫ f = t)
    (x y : W ⟶ pullback g (pullback.fst f a))
    (k : x ≫ pullback.fst g (pullback.fst f a) = y ≫ pullback.fst g (pullback.fst f a)) :
    (along (d.baseChange f) g h).transport x y k =
      (d.baseChange t).transport (x ≫ chartMap g h a) (y ≫ chartMap g h a)
        (by rw [Category.assoc, Category.assoc, chartMap_fst, k]) := by
  subst t
  exact d.baseChange_comp_transport f g x y k

/-- The canonical descent arrow of a global object, on the actual two iterated charts. -/
def canonical (f : X ⟶ S) : OverlapIso (d.baseChange f) where
  arrow := (d.baseChange (base f)).transport
    (pullback.fst (pullback.fst (p1 f) (pullback.fst f a))
      (pullback.fst (p2 f) (pullback.fst f a)) ≫
      chartMap (p1 f) (show p1 f ≫ f = base f from rfl) a)
    (pullback.snd _ _ ≫ chartMap (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm) a)
    (by rw [Category.assoc, Category.assoc, chartMap_fst, chartMap_fst, pullback.condition])
  source := by rw [Datum.transport_s, Category.assoc, along_pull_obj]
  target := by rw [Datum.transport_t, Category.assoc, along_pull_obj]
  natural i j h := by
    simp only [CrossSquare, CrossLeft, CrossRight, along_pull_transport,
      Datum.pre_transport, Category.assoc, Datum.transport_comp]

theorem forget_eq (x x' : W ⟶ pullback f a)
    (k : x ≫ pullback.fst f a ≫ f = x' ≫ pullback.fst f a ≫ f) :
    (x ≫ pullback.snd f a) ≫ a = (x' ≫ pullback.snd f a) ≫ a := by
  rw [Category.assoc, Category.assoc, ← pullback.condition, k]

theorem transition_canonical (x x' : W ⟶ pullback f a)
    (k : x ≫ pullback.fst f a ≫ f = x' ≫ pullback.fst f a ≫ f) :
    transition (canonical d f) x x' k =
      d.transport (x ≫ pullback.snd f a) (x' ≫ pullback.snd f a) (forget_eq x x' k) := by
  simp only [transition, canonical, CrossIso.eval, Datum.pre_transport,
    Datum.baseChange_transport, Category.assoc, pullback.lift_fst_assoc,
    pullback.lift_snd_assoc, chartMap_snd, chart₁, chart₂]

theorem canonical_cocycle (f : X ⟶ S) : Cocycle (canonical d f) := by
  intro T x y z h k
  simp only [transition_canonical, Datum.transport_comp]

end Canonical

variable {p : A ⟶ X} {q : B ⟶ X} {o : C ⟶ X} {l : Datum (D.baseChange f) p}
  {m : Datum (D.baseChange f) q} {n : Datum (D.baseChange f) o}
  {v : OverlapIso l} {w : OverlapIso m} {z : OverlapIso n}

/-- The local arrow evaluated over `X` and projected to the original atlas. -/
def projected (r : CrossIso l m) (x : W ⟶ A) (y : W ⟶ B) (u : x ≫ p = y ≫ q) : W ⟶ D.R :=
  r.eval x y u ≫ rMap f D

@[simp] theorem projected_s (r : CrossIso l m) (x : W ⟶ A) (y : W ⟶ B) (u : x ≫ p = y ≫ q) :
    projected r x y u ≫ D.s = x ≫ l.obj ≫ uMap f D := by
  rw [projected, Category.assoc, ← s_map, ← Category.assoc, CrossIso.eval_s, Category.assoc]

@[simp] theorem projected_t (r : CrossIso l m) (x : W ⟶ A) (y : W ⟶ B) (u : x ≫ p = y ≫ q) :
    projected r x y u ≫ D.t = y ≫ m.obj ≫ uMap f D := by
  rw [projected, Category.assoc, ← t_map, ← Category.assoc, CrossIso.eval_t, Category.assoc]

theorem pre_projected (r : CrossIso l m) (j : V ⟶ W) (x : W ⟶ A) (y : W ⟶ B)
    (u : x ≫ p = y ≫ q) : j ≫ projected r x y u =
      projected r (j ≫ x) (j ≫ y) (by simp only [Category.assoc, u]) := by
  rw [projected, ← Category.assoc, CrossIso.pre_eval, projected]

theorem over_base (f : X ⟶ S) {x : W ⟶ A} {y : W ⟶ B} (u : x ≫ p = y ≫ q) :
    x ≫ p ≫ f = y ≫ q ≫ f := by rw [← Category.assoc, u, Category.assoc]

/-- Commutation with the two descent arrows on every chart of the double overlap.
The two rows are over possibly different `X`-points with the same image in `S`. -/
def Commutes (v : OverlapIso l) (w : OverlapIso m) (r : CrossIso l m) : Prop :=
  ∀ {T : Scheme.{0}} (x x' : T ⟶ A) (y y' : T ⟶ B)
    (u : x ≫ p = y ≫ q) (u' : x' ≫ p = y' ≫ q) (h : x ≫ p ≫ f = x' ≫ p ≫ f),
    D.join (transition v x x' h) (projected r x' y' u') (by rw [transition_t, projected_s]) =
    D.join (projected r x y u)
      (transition w y y' ((over_base f u).symm.trans (h.trans (over_base f u'))))
      (by rw [projected_t, transition_s])

theorem commutes_baseChange {d : Datum D a} {e : Datum D b} (f : X ⟶ S) (r : CrossIso d e) :
    Commutes (canonical d f) (canonical e f) (r.baseChange f) := by
  intro T x x' y y' u u' h
  simp only [transition_canonical, projected, CrossIso.eval_baseChange_map]
  exact r.square _ _ _ _ (CrossIso.forget_condition f x y u)
    (CrossIso.forget_condition f x' y' u') (forget_eq x x' h)

variable [GroupoidLaws D]

theorem commutes_refl (c : Cocycle v) : Commutes v v (CrossIso.refl l) := by
  intro T x x' y y' u u' h
  simp only [projected, CrossIso.eval_refl, ← transition_local v c]
  exact (c x x' y' h (over_base f u')).trans
    (c x y y' (over_base f u) ((over_base f u).symm.trans (h.trans (over_base f u')))).symm

theorem projected_symm (r : CrossIso l m) (y : W ⟶ B) (x : W ⟶ A) (u : y ≫ q = x ≫ p) :
    projected r.symm y x u = projected r x y u.symm ≫ D.inv := by
  simp only [projected, CrossIso.eval_symm, Category.assoc, inv_map]

theorem Commutes.symm {r : CrossIso l m} (hr : Commutes v w r) : Commutes w v r.symm := by
  intro T y y' x x' u u' h
  have k := (over_base f u).symm.trans (h.trans (over_base f u'))
  have H := hr x x' y y' u.symm u'.symm k
  simp only [projected_symm]
  have he := crossRatio_of_join (D := D) (projected r x y u.symm) (transition w y y' h)
    (by rw [projected_t, transition_s])
  have he' : D.join (projected r x y u.symm ≫ D.inv)
      (D.join (transition v x x' k) (projected r x' y' u'.symm) (by simp [transition_t]))
        (by simp [transition_s]) = transition w y y' h :=
    (Datum.join_congr (D := D) (h' := by simp) rfl H).trans he
  refine Eq.trans (Datum.join_congr (D := D) (h' := by simp) he'.symm rfl) ?_
  have ha := GroupoidLaws.assoc (D := D) (projected r x y u.symm ≫ D.inv)
    (transition v x x' k) (projected r x' y' u'.symm) (by simp [transition_s])
    (by simp [transition_t])
  refine Eq.trans (Datum.join_congr (D := D) (h' := by simp) ha.symm rfl) ?_
  exact join_divide (D := D) _ _ _

variable [Etale q] [Surjective q]

theorem projected_comp (r : CrossIso l m) (s : CrossIso m n) (x : W ⟶ A) (y : W ⟶ B)
    (b : W ⟶ C) (u : x ≫ p = y ≫ q) (k : y ≫ q = b ≫ o) :
    projected (r.comp s) x b (u.trans k) =
      D.join (projected r x y u) (projected s y b k) (by simp) := by
  rw [projected, r.eval_comp s x y b u k, join_map]
  rfl

private theorem paste {r : CrossIso l m} {s : CrossIso m n} (hr : Commutes v w r)
    (hs : Commutes w z s) (x x' : W ⟶ A) (y y' : W ⟶ B) (b b' : W ⟶ C)
    (u : x ≫ p = y ≫ q) (k : y ≫ q = b ≫ o) (u' : x' ≫ p = y' ≫ q) (k' : y' ≫ q = b' ≫ o)
    (h : x ≫ p ≫ f = x' ≫ p ≫ f) :
    D.join (transition v x x' h) (projected (r.comp s) x' b' (u'.trans k'))
      (by rw [transition_t, projected_s]) =
    D.join (projected (r.comp s) x b (u.trans k))
      (transition z b b' ((over_base f (u.trans k)).symm.trans (h.trans (over_base f (u'.trans k')))))
      (by rw [projected_t, transition_s]) := by
  simp only [projected_comp r s x y b u k, projected_comp r s x' y' b' u' k']
  refine Eq.trans (GroupoidLaws.assoc (D := D) _ _ _ (by simp [transition_t]) _).symm ?_
  refine Eq.trans (Datum.join_congr (D := D) (h' := by simp [transition_t])
    (hr x x' y y' u u' h) rfl) ?_
  refine Eq.trans (GroupoidLaws.assoc (D := D) _ _ _ _ (by simp [transition_t])) ?_
  refine Eq.trans (Datum.join_congr (D := D) (h' := by simp) rfl
    (hs y y' b b' k k' ((over_base f u).symm.trans (h.trans (over_base f u'))))) ?_
  exact (GroupoidLaws.assoc (D := D) _ _ _ _ _).symm

/-- Lift both rows separately to the intermediate chart, then cancel the two covers. -/
theorem Commutes.comp {r : CrossIso l m} {s : CrossIso m n} (hr : Commutes v w r)
    (hs : Commutes w z s) : Commutes v z (r.comp s) := by
  intro T x x' b b' u u' h
  let i := pullback.fst (x ≫ p) q
  let y := pullback.snd (x ≫ p) q
  let j := pullback.fst ((i ≫ x') ≫ p) q
  let y' := pullback.snd ((i ≫ x') ≫ p) q
  have hi : i ≫ x ≫ p = y ≫ q := pullback.condition
  have hj : j ≫ (i ≫ x') ≫ p = y' ≫ q := pullback.condition
  apply (cancel_epi i).mp
  apply (cancel_epi j).mp
  simp only [Atlas.pre_join, pre_transition, pre_projected]
  refine paste hr hs _ _ (j ≫ y) y' _ _ ?_ ?_ ?_ ?_ ?_
  · simp only [Category.assoc, hi]
  · simp only [Category.assoc, ← hi, u]
  · exact (Category.assoc j (i ≫ x') p).trans hj
  · rw [← hj]; simp only [Category.assoc, u']

section Matching
variable {d : Datum D a} {e : Datum D b}
  {r : CrossIso (d.baseChange f) (e.baseChange f)}

/-- With the two original chart coordinates fixed, both horizontal arrows
are identities. Thus the projected arrow is independent of its `X`-coordinate. -/
theorem Commutes.fixed_chart (hr : Commutes (canonical d f) (canonical e f) r)
    (x x' : W ⟶ pullback f a) (y y' : W ⟶ pullback f b)
    (u : x ≫ pullback.fst f a = y ≫ pullback.fst f b)
    (u' : x' ≫ pullback.fst f a = y' ≫ pullback.fst f b)
    (hx : x ≫ pullback.snd f a = x' ≫ pullback.snd f a)
    (hy : y ≫ pullback.snd f b = y' ≫ pullback.snd f b) :
    projected r x y u = projected r x' y' u' := by
  have h : x ≫ pullback.fst f a ≫ f = x' ≫ pullback.fst f a ≫ f := by
    rw [pullback.condition, ← Category.assoc, hx, Category.assoc]
  have H := hr x x' y y' u u' h
  simp only [transition_canonical, hx, ← hy, Datum.transport_refl] at H
  refine Eq.trans (GroupoidLaws.right (D := D) (projected r x y u)).symm ?_
  refine Eq.trans ?_ (GroupoidLaws.left (D := D) (projected r x' y' u'))
  have h₁ : projected r x y u ≫ D.t = (y ≫ pullback.snd f b) ≫ e.obj := by
    rw [projected_t, Datum.baseChange_obj_map, Category.assoc]
  have h₂ : projected r x' y' u' ≫ D.s = (x' ≫ pullback.snd f a) ≫ d.obj := by
    rw [projected_s, Datum.baseChange_obj_map, Category.assoc]
  simpa only [← Category.assoc, h₁, h₂] using H.symm

omit [GroupoidLaws D] in
private theorem projected_overlap (i : W ⟶ overlap f a b) :
    projected r (i ≫ left f a b) (i ≫ right f a b)
      (by simp only [left, right, Category.assoc, pullback.condition]) = i ≫ r.arrow ≫ rMap f D := by
  unfold projected CrossIso.eval
  rw [Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd, left, right]

/-- The local commutative square implies equality of the two restrictions
on the kernel pair, with no covering assumption needed for this implication. -/
theorem Commutes.matches (hr : Commutes (canonical d f) (canonical e f) r) : r.Matches := by
  let u := pullback.fst a b ≫ a
  let i := project (p1 f) (show p1 f ≫ f = base f from rfl) u ≫ (overlapIso f a b).inv
  let j := project (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm) u ≫ (overlapIso f a b).inv
  have hij : i ≫ forget f a b = j ≫ forget f a b := by
    simp only [i, j, u, Category.assoc, inv_forget, project_snd]
  apply RelativeIso.eq_of_arrow_eq
  change _ ≫ (overlapIso f a b).inv ≫ r.arrow ≫ rMap f D =
    _ ≫ (overlapIso f a b).inv ≫ r.arrow ≫ rMap f D
  rw [← Category.assoc, ← Category.assoc (project (p2 f) _ _)]
  refine (projected_overlap (r := r) i).symm.trans (Eq.trans ?_ (projected_overlap (r := r) j))
  apply hr.fixed_chart
  · simpa only [Category.assoc, forget_fst] using congrArg (· ≫ pullback.fst a b) hij
  · simpa only [Category.assoc, forget_snd] using congrArg (· ≫ pullback.snd a b) hij

theorem commutes_iff_matches [Etale f] [Surjective f] :
    Commutes (canonical d f) (canonical e f) r ↔ r.Matches := by
  refine ⟨Commutes.matches, fun h => ?_⟩
  obtain ⟨s, rfl, _⟩ := r.matches_iff_existsUnique.mp h
  exact commutes_baseChange f s

end Matching

/-- Formula for the comparison on an arbitrary lift to the pulled-back
composite cover, with the first coordinate determined by the local point. -/
theorem projected_comparison (c : Cocycle v) (x : W ⟶ pullback f (p ≫ f)) (y : W ⟶ A)
    (u : x ≫ pullback.fst f (p ≫ f) = y ≫ p) : projected (comparison v c) x y u =
      transition v (x ≫ pullback.snd f (p ≫ f)) y
        (by rw [Category.assoc, ← pullback.condition, ← Category.assoc, u, Category.assoc]) := by
  have k : (x ≫ pullback.snd f (p ≫ f)) ≫ p ≫ f = y ≫ p ≫ f := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, u, Category.assoc]
  have hl : pullback.lift (y ≫ p) (x ≫ pullback.snd f (p ≫ f))
      (show (y ≫ p) ≫ f = (x ≫ pullback.snd f (p ≫ f)) ≫ p ≫ f by rw [Category.assoc, k]) = x := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans u.symm
    · exact pullback.lift_snd ..
  simpa only [projected, hl] using comparison_eval v c (x ≫ pullback.snd f (p ≫ f)) y k

/-- The effective comparison intertwines the *specified* overlap arrow with
the canonical one of the glued presentation. -/
theorem commutes_comparison (c : Cocycle v) :
    Commutes (canonical (glue v c) f) v (comparison v c) := by
  intro T x x' y y' u u' h
  simp only [transition_canonical, glue_transport, projected_comparison]
  exact (c _ _ _ _ _).trans (c _ _ _ _ _).symm

/-! ## Intrinsic form of the morphism equation on the double intersection -/

section OverlapSquare

/-- Pull a local arrow back to a leg of the overlap and use the atlas comparison. -/
def mapAlong (r : CrossIso l m) (g : Y ⟶ X) (h : g ≫ f = t) :
    CrossIso (along l g h) (along m g h) := by
  subst t
  let i := r.baseChange g
  change CrossIso (l.baseChange g).toComposite (m.baseChange g).toComposite
  refine ⟨i.arrow ≫ (compRIso f g D).hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, compR_source, ← Category.assoc, i.source, Category.assoc]; rfl
  · rw [Category.assoc, compR_target, ← Category.assoc, i.target, Category.assoc]; rfl
  · intro T x y k
    have H := i.natural x y k
    unfold CrossSquare at H ⊢
    simpa only [CrossLeft, CrossRight, Datum.toComposite_transport, compR_join, Category.assoc]
      using congrArg (· ≫ (compRIso f g D).hom) H

omit [GroupoidLaws D] [Etale q] [Surjective q] in
theorem projected_mapAlong (r : CrossIso l m) (g : Y ⟶ X) (h : g ≫ f = t)
    (x : W ⟶ pullback g p) (y : W ⟶ pullback g q)
    (k : x ≫ pullback.fst g p = y ≫ pullback.fst g q) :
    projected (mapAlong r g h) x y k = projected r (x ≫ pullback.snd g p)
      (y ≫ pullback.snd g q) (CrossIso.forget_condition g x y k) := by
  subst t
  change (pullback.lift x y k ≫ (r.baseChange g).arrow ≫ (compRIso f g D).hom) ≫ _ = _
  rw [← Category.assoc, Category.assoc, compR_map, ← Category.assoc]
  exact congrArg (· ≫ rMap f D) (CrossIso.eval_baseChange_map g r x y k)

omit [GroupoidLaws D] in
private theorem leg_condition (i : W ⟶ pullback (p1 f) p) (j : W ⟶ pullback (p2 f) p)
    (u : i ≫ pullback.fst (p1 f) p = j ≫ pullback.fst (p2 f) p) :
    (i ≫ pullback.snd (p1 f) p) ≫ p ≫ f = (j ≫ pullback.snd (p2 f) p) ≫ p ≫ f := by
  simp only [Category.assoc, ← pullback.condition_assoc, ← p1_base]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p1 f ≫ f) u).trans (Category.assoc _ _ _))

omit [GroupoidLaws D] in
theorem projected_transition (v : OverlapIso l) (i : W ⟶ pullback (p1 f) p)
    (j : W ⟶ pullback (p2 f) p) (u : i ≫ pullback.fst (p1 f) p = j ≫ pullback.fst (p2 f) p) :
    projected v i j u = transition v (i ≫ pullback.snd (p1 f) p) (j ≫ pullback.snd (p2 f) p)
      (leg_condition i j u) := by
  let x := i ≫ pullback.snd (p1 f) p
  let y := j ≫ pullback.snd (p2 f) p
  have k := leg_condition i j u
  have hs : span x y k = i ≫ pullback.fst (p1 f) p := by
    apply pullback.hom_ext
    · exact (span_fst x y k).trans (by simp only [x, Category.assoc, ← pullback.condition]; rfl)
    · exact (span_snd x y k).trans (by rw [u]; simp only [y, Category.assoc, ← pullback.condition]; rfl)
  have hi : chart₁ x y k = i := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans hs
    · exact pullback.lift_snd ..
  have hj : chart₂ x y k = j := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans (hs.trans u)
    · exact pullback.lift_snd ..
  change projected v i j u = transition v x y k
  simp only [transition, projected, hi, hj]

variable [Etale p] [Surjective p]

set_option maxHeartbeats 320000 in
/-- The test-scheme equation is exactly the equality of the two composites of
actual cross-isomorphisms over `X ×[S] X`, even for noncanonical local data. -/
theorem commutes_iff_overlap_square (v : OverlapIso l) (w : OverlapIso m) (r : CrossIso l m) :
    Commutes v w r ↔
      v.comp (mapAlong r (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm)) =
      (mapAlong r (p1 f) (show p1 f ≫ f = base f from rfl)).comp w := by
  let r₁ := mapAlong r (p1 f) (show p1 f ≫ f = base f from rfl)
  let r₂ := mapAlong r (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm)
  change Commutes v w r ↔ v.comp r₂ = r₁.comp w
  constructor
  · intro H
    let a₂ := pullback.fst (p2 f) p
    let b₁ := pullback.fst (p1 f) q
    apply CrossIso.eval_ext_of_lift (pullback.fst a₂ b₁ ≫ a₂)
    intro T i z l' u u'
    let j := z ≫ pullback.fst a₂ b₁
    let k := z ≫ pullback.snd a₂ b₁
    have e : j ≫ a₂ = k ≫ b₁ := by simp only [j, k, Category.assoc, pullback.condition]
    have hi : i ≫ pullback.fst (p1 f) p = j ≫ a₂ := u.trans (Category.assoc _ _ _).symm
    have hl : j ≫ a₂ = l' ≫ pullback.fst (p2 f) q := (Category.assoc _ _ _).trans u'
    apply arrow_ext (base f) D
    · simp only [← s_base, ← Category.assoc, CrossIso.eval_s]
    · refine (projected_comp v r₂ i j l' hi hl).trans ?_
      refine Eq.trans ?_ (projected_comp r₁ w i k l' (hi.trans e) (e.symm.trans hl)).symm
      have H' := H _ _ _ _ (CrossIso.forget_condition (p1 f) i k (hi.trans e))
        (CrossIso.forget_condition (p2 f) j l' hl) (leg_condition i j hi)
      refine Eq.trans ?_ (H'.trans ?_)
      · exact Datum.join_congr (D := D) (projected_transition v i j hi)
          (projected_mapAlong r (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm) j l' hl)
      · exact (Datum.join_congr (D := D)
          (projected_mapAlong r (p1 f) (show p1 f ≫ f = base f from rfl) i k (hi.trans e))
          (projected_transition w k l' (e.symm.trans hl))).symm
  · intro H T x x' y y' u u' h
    have k := (over_base f u).symm.trans (h.trans (over_base f u'))
    have hs : span x x' h = span y y' k := by
      apply pullback.hom_ext <;> simp only [span, pullback.lift_fst, pullback.lift_snd, u, u']
    have hi : chart₁ x x' h ≫ pullback.fst (p1 f) p = chart₁ y y' k ≫ pullback.fst (p1 f) q := by
      simp only [chart₁, pullback.lift_fst, hs]
    have hj : chart₂ x x' h ≫ pullback.fst (p2 f) p = chart₂ y y' k ≫ pullback.fst (p2 f) q := by
      simp only [chart₂, pullback.lift_fst, hs]
    have he := (projected_comp v r₂ _ _ _ (chart_eq x x' h) hj).symm.trans
      ((congrArg (fun a => projected a (chart₁ x x' h) (chart₂ y y' k)
        ((chart_eq x x' h).trans hj)) H).trans (projected_comp r₁ w _ _ _ hi (chart_eq y y' k)))
    have hr₁ : projected r₁ (chart₁ x x' h) (chart₁ y y' k) hi = projected r x y u := by
      simpa only [chart₁, pullback.lift_snd] using
        projected_mapAlong r (p1 f) (show p1 f ≫ f = base f from rfl) _ _ hi
    have hr₂ : projected r₂ (chart₂ x x' h) (chart₂ y y' k) hj = projected r x' y' u' := by
      simpa only [chart₂, pullback.lift_snd] using
        projected_mapAlong r (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm) _ _ hj
    refine Eq.trans ?_ (he.trans ?_)
    · exact Datum.join_congr (D := D) rfl hr₂.symm
    · exact Datum.join_congr (D := D) hr₁ rfl

end OverlapSquare

end Bridge434.Cech.EtaleGlue

namespace Positive.Output.Descent
variable {S X : Scheme.{0}} {D : Atlas S} {f : X ⟶ S}

/-- Local descent data for one map. Neither a global object nor an
effectivity witness is part of this definition. -/
structure CoverData (D : Atlas S) (f : X ⟶ S) where
  L : Descent (D.baseChange f)
  v : OverlapIso L.datum
  c : Cocycle v

variable [GroupoidLaws D]

/-- The groupoid of local descent data and equivariant local arrows. -/
instance coverDataGroupoid : Groupoid.{0} (CoverData D f) where
  Hom P Q := {r : CrossIso P.L.datum Q.L.datum // Commutes P.v Q.v r}
  id P := ⟨CrossIso.refl _, commutes_refl P.c⟩
  comp r s := ⟨r.val.comp s.val, Commutes.comp r.property s.property⟩
  id_comp r := Subtype.ext (CrossIso.refl_comp r.val)
  comp_id r := Subtype.ext (CrossIso.comp_refl r.val)
  assoc r s t := Subtype.ext (CrossIso.comp_assoc r.val s.val t.val)
  inv r := ⟨r.val.symm, Commutes.symm r.property⟩
  inv_comp r := Subtype.ext (CrossIso.symm_comp r.val)
  comp_inv r := Subtype.ext (CrossIso.comp_symm r.val)

/-- Forget the descent arrow. -/
def CoverData.forgetFunctor (D : Atlas S) [GroupoidLaws D] (f : X ⟶ S) :
    CoverData D f ⥤ Descent (D.baseChange f) where
  obj P := P.L
  map r := r.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance CoverData.forgetFunctor_faithful : (CoverData.forgetFunctor D f).Faithful where
  map_injective h := Subtype.ext h

/-- Restrict presentations and arrows, equipping them with the canonical descent data. -/
def comparisonFunctor (D : Atlas S) [GroupoidLaws D] (f : X ⟶ S) : Descent D ⥤ CoverData D f where
  obj P := ⟨P.pull f, canonical P.datum f, canonical_cocycle P.datum f⟩
  map r := ⟨CrossIso.baseChange r f, commutes_baseChange f r⟩
  map_id P := Subtype.ext (CrossIso.baseChange_refl f P.datum)
  map_comp r s := Subtype.ext (CrossIso.baseChange_comp f r s)

theorem comparisonFunctor_forget :
    comparisonFunctor D f ⋙ CoverData.forgetFunctor D f = restrictionFunctor f := rfl

variable [Etale f] [Surjective f]

/-- Every equivariant local arrow between canonical objects has a unique global lift. -/
theorem comparison_existsUnique {P Q : Descent D}
    (r : (comparisonFunctor D f).obj P ⟶ (comparisonFunctor D f).obj Q) :
    ∃! s : P ⟶ Q, (comparisonFunctor D f).map s = r := by
  have h : CrossIso.Matches (d := P.datum) (e := Q.datum) (f := f) r.val :=
    Commutes.matches r.property
  obtain ⟨s, hs, hs'⟩ := (hom_existsUnique f P Q r.val).mp h
  exact ⟨s, Subtype.ext hs, fun t ht => hs' t (congrArg Subtype.val ht)⟩

instance comparisonFunctor_full : (comparisonFunctor D f).Full where
  map_surjective r := (comparison_existsUnique r).exists

instance comparisonFunctor_faithful : (comparisonFunctor D f).Faithful where
  map_injective {_ _} {r s} h := (CrossIso.baseChange_eq_iff f r s).mp (congrArg Subtype.val h)

/-- The isomorphism lives in the category of descent data, including the overlap equation. -/
def CoverData.gluingIso (P : CoverData D f) :
    (comparisonFunctor D f).obj (glueObject P.L P.v P.c) ≅ P :=
  asIso (show (comparisonFunctor D f).obj (glueObject P.L P.v P.c) ⟶ P from
    ⟨comparison P.v P.c, commutes_comparison P.c⟩)

instance comparisonFunctor_essSurj : (comparisonFunctor D f).EssSurj :=
  ⟨fun P => ⟨glueObject P.L P.v P.c, ⟨P.gluingIso⟩⟩⟩

instance comparisonFunctor_isEquivalence : (comparisonFunctor D f).IsEquivalence where

/-- The quasi-inverse uses the given local chart with its composite cover.
On arrows it descends the conjugate by the two gluing comparisons. -/
def gluingFunctor (D : Atlas S) [GroupoidLaws D] (f : X ⟶ S) [Etale f] [Surjective f] :
    CoverData D f ⥤ Descent D where
  obj P := glueObject P.L P.v P.c
  map {P Q} r := (comparisonFunctor D f).preimage (P.gluingIso.hom ≫ r ≫ Q.gluingIso.inv)
  map_id P := by apply (comparisonFunctor D f).map_injective; simp
  map_comp r s := by apply (comparisonFunctor D f).map_injective; simp

/-- For a single étale surjection, comparison is an equivalence of groupoids.
The inverse on objects is the explicit effective descent construction. -/
def stackEquivalence (D : Atlas S) [GroupoidLaws D] (f : X ⟶ S) [Etale f] [Surjective f] :
    Descent D ≌ CoverData D f where
  functor := comparisonFunctor D f
  inverse := gluingFunctor D f
  unitIso := NatIso.ofComponents
    (fun P => ((comparisonFunctor D f).preimageIso ((comparisonFunctor D f).obj P).gluingIso).symm)
    (fun r => (comparisonFunctor D f).map_injective (by simp [gluingFunctor]))
  counitIso := NatIso.ofComponents (fun P => P.gluingIso) (by simp [gluingFunctor])

end Positive.Output.Descent
end

#print axioms Bridge434.Cech.EtaleGlue.commutes_iff_overlap_square
#print axioms Bridge434.Cech.EtaleGlue.commutes_iff_matches
#print axioms Bridge434.Cech.EtaleGlue.commutes_comparison
#print axioms Positive.Output.Descent.comparison_existsUnique
#print axioms Positive.Output.Descent.comparisonFunctor_isEquivalence
#print axioms Positive.Output.Descent.stackEquivalence
