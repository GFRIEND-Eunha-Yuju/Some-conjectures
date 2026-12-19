import DescentGroupoid

/-!
# Étale descent for the groupoid of Čech presentations

The two restrictions to the double overlap are compared over its single
structure morphism. We descend the underlying map into the arrow scheme and
check its naturality after an étale surjection of each test scheme.

For objects we take an actual isomorphism over the double overlap. The
cocycle is evaluated on all test schemes and lifts into the local chart.
The composite cover carries a global object, with a compatible comparison
isomorphism on the given cover.
-/

open AlgebraicGeometry CategoryTheory Limits
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2500
set_option backward.isDefEq.respectTransparency false

namespace Bridge434.Cech
open BaseChange
variable {S X A B W : Scheme.{0}} {f : X ⟶ S} {D : Atlas S}
  {a : A ⟶ S} {b : B ⟶ S} {d : Datum D a} {e : Datum D b}

/-- Equality over the two projections of the Čech nerve of `f`. -/
def RelativeIso.Matches (v : RelativeIso f d e) : Prop :=
  v.restrictAlong (p1 f) (show p1 f ≫ f = base f from rfl) =
    v.restrictAlong (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm)

theorem CrossIso.restrictTo_matches (r : CrossIso d e) (f : X ⟶ S) :
    (r.restrictTo f).Matches := by
  unfold RelativeIso.Matches
  rw [restrictAlong_comp, restrictAlong_comp]

/-- Test the overlap equation on the kernel pair of the pulled-back cover. -/
private theorem matches_kernel_pair {C R : Scheme.{0}} (q : C ⟶ S) (u : pullback f q ⟶ R)
    (h : project (p1 f) (show p1 f ≫ f = base f from rfl) q ≫ u =
      project (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm) q ≫ u)
    (i j : W ⟶ pullback f q) (hij : i ≫ pullback.snd f q = j ≫ pullback.snd f q) :
    i ≫ u = j ≫ u := by
  let x := i ≫ pullback.fst f q
  let y := j ≫ pullback.fst f q
  have l : x ≫ f = y ≫ f := by
    simp only [x, y, Category.assoc, pullback.condition]
    rw [← Category.assoc, hij, Category.assoc]
  let t := pullback.lift x y l
  have ht : t ≫ base f = (i ≫ pullback.snd f q) ≫ q := by
    rw [base, ← Category.assoc, show t ≫ pullback.fst f f = x from pullback.lift_fst ..]
    simp only [x, Category.assoc, pullback.condition]
  let k := pullback.lift t (i ≫ pullback.snd f q) ht
  have hi : k ≫ project (p1 f) (show p1 f ≫ f = base f from rfl) q = i := by
    apply pullback.hom_ext
    · rw [Category.assoc, project_fst, ← Category.assoc]
      simp only [k, t, p1, pullback.lift_fst, x]
    · rw [Category.assoc, project_snd]; exact pullback.lift_snd ..
  have hj : k ≫ project (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm) q = j := by
    apply pullback.hom_ext
    · rw [Category.assoc, project_fst, ← Category.assoc]
      simp only [k, t, p2, pullback.lift_fst, pullback.lift_snd, y]
    · rw [Category.assoc, project_snd]; exact (pullback.lift_snd ..).trans hij
  simpa only [← Category.assoc, hi, hj] using congrArg (k ≫ ·) h

/-- No integrality or finiteness hypothesis on the base map is required. -/
theorem RelativeIso.existsUnique_of_matches [Etale f] [Surjective f] (v : RelativeIso f d e)
    (hv : v.Matches) : ∃! r : CrossIso d e, r.restrictTo f = v := by
  let q := pullback.fst a b ≫ a
  let u := pullback.snd f q
  have hk : pullback.fst u u ≫ v.arrow = pullback.snd u u ≫ v.arrow :=
    matches_kernel_pair (f := f) q v.arrow (congrArg RelativeIso.arrow hv) _ _ pullback.condition
  obtain ⟨r, hr, _⟩ := etale_desc_existsUnique u v.arrow hk
  have hs : r ≫ D.s = pullback.fst a b ≫ d.obj := by
    apply (cancel_epi u).mp
    rw [← Category.assoc, hr]; exact v.source
  have ht : r ≫ D.t = pullback.snd a b ≫ e.obj := by
    apply (cancel_epi u).mp
    rw [← Category.assoc, hr]; exact v.target
  have hn : ∀ {V : Scheme.{0}} (i j : V ⟶ pullback a b)
      (h : i ≫ pullback.fst a b ≫ a = j ≫ pullback.fst a b ≫ a),
      CrossSquare d e r hs ht i j h := by
    intro V i j h
    let k := pullback.snd f (i ≫ q)
    let g := pullback.fst f (i ≫ q)
    have hi : g ≫ f = (k ≫ i) ≫ q := by rw [Category.assoc]; exact pullback.condition
    have hj : g ≫ f = (k ≫ j) ≫ q := by
      rw [hi, Category.assoc, Category.assoc]; exact congrArg (k ≫ ·) h
    have hv' := v.natural g (k ≫ i) (k ≫ j) hi hj
    rw [← hr] at hv'
    unfold CrossSquare
    apply (cancel_epi k).mp
    rw [crossLeft_pre, crossRight_pre]
    exact (relativeSquare_restrict r hs ht g _ _ hi hj).mp hv'
  let R : CrossIso d e := ⟨r, hs, ht, hn⟩
  have hR : R.restrictTo f = v := RelativeIso.eq_of_arrow_eq hr
  exact ⟨R, hR, fun s hs' => CrossIso.restrictTo_injective f (hs'.trans hR.symm)⟩

namespace CrossIso

/-- Matching for an actual arrow of the base-changed atlas. -/
def Matches (v : CrossIso (d.baseChange f) (e.baseChange f)) : Prop := v.toRelative.Matches

/-- Take an actual second base change and identify its iterated atlas and
covers with the single pullback along the specified composite. -/
def overlapRestriction {Y : Scheme.{0}} {t : Y ⟶ S}
    (v : CrossIso (d.baseChange f) (e.baseChange f)) (g : Y ⟶ X) (h : g ≫ f = t) :
    CrossIso (d.baseChange t) (e.baseChange t) :=
  h ▸ baseChangeCompIsoEquiv f g d e (v.baseChange g)

theorem overlapRestriction_eq {Y : Scheme.{0}} {t : Y ⟶ S}
    (v : CrossIso (d.baseChange f) (e.baseChange f)) (g : Y ⟶ X) (h : g ≫ f = t) :
    v.overlapRestriction g h = (v.toRelative.restrictAlong g h).toCrossIso := by
  subst t
  exact baseChangeCompIsoEquiv_restrict v g

/-- The matching equation can be stated entirely on actual base-changed atlases. -/
theorem matches_iff_overlap (v : CrossIso (d.baseChange f) (e.baseChange f)) :
    v.Matches ↔
      v.overlapRestriction (p1 f) (show p1 f ≫ f = base f from rfl) =
      v.overlapRestriction (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm) := by
  rw [overlapRestriction_eq, overlapRestriction_eq]
  exact (baseChangeIsoEquiv (base f) d e).symm.injective.eq_iff.symm

theorem matches_iff_existsUnique [Etale f] [Surjective f]
    (v : CrossIso (d.baseChange f) (e.baseChange f)) :
    v.Matches ↔ ∃! r : CrossIso d e, r.baseChange f = v := by
  constructor
  · intro hv
    obtain ⟨r, hr, _⟩ := v.toRelative.existsUnique_of_matches hv
    have he : r.baseChange f = v := by
      apply (baseChangeIsoEquiv f d e).injective
      change (r.baseChange f).toRelative = v.toRelative
      rw [baseChange_toRelative, hr]
    exact ⟨r, he, fun s hs => (baseChange_eq_iff f s r).mp (hs.trans he.symm)⟩
  · rintro ⟨r, rfl, _⟩
    unfold Matches
    rw [baseChange_toRelative]
    exact r.restrictTo_matches f

/-- Direct descent criterion with both actual pullbacks over the double overlap. -/
theorem overlap_eq_iff_existsUnique [Etale f] [Surjective f]
    (v : CrossIso (d.baseChange f) (e.baseChange f)) :
    v.overlapRestriction (p1 f) (show p1 f ≫ f = base f from rfl) =
      v.overlapRestriction (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm) ↔
    ∃! r : CrossIso d e, r.baseChange f = v :=
  v.matches_iff_overlap.symm.trans v.matches_iff_existsUnique

/-- The equalizer of the two overlap maps is the original set of arrows. -/
def etaleDescentEquiv (f : X ⟶ S) [Etale f] [Surjective f] (d : Datum D a) (e : Datum D b) :
    CrossIso d e ≃ {v : CrossIso (d.baseChange f) (e.baseChange f) // v.Matches} :=
  Equiv.ofBijective (fun r => ⟨r.baseChange f, (matches_iff_existsUnique _).mpr
    ⟨r, rfl, fun s => (baseChange_eq_iff f s r).mp⟩⟩) (by
      constructor
      · exact fun r s h => (baseChange_eq_iff f r s).mp (congrArg Subtype.val h)
      · rintro ⟨v, hv⟩
        obtain ⟨r, hr, _⟩ := (matches_iff_existsUnique v).mp hv
        exact ⟨r, Subtype.ext hr⟩)

end CrossIso
end Bridge434.Cech

open Bridge434.Cech
namespace Positive.Output.Descent
variable {S X : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  (f : X ⟶ S) [Etale f] [Surjective f] (P Q : Descent D)

theorem hom_existsUnique (v : P.pull f ⟶ Q.pull f) :
    CrossIso.Matches (d := P.datum) (e := Q.datum) (f := f) v ↔
      ∃! r : P ⟶ Q, (restrictionFunctor (D := D) f).map r = v :=
  CrossIso.matches_iff_existsUnique (d := P.datum) (e := Q.datum) (f := f) v

def homDescentEquiv : (P ⟶ Q) ≃
    {v : P.pull f ⟶ Q.pull f // CrossIso.Matches (d := P.datum) (e := Q.datum) (f := f) v} :=
  CrossIso.etaleDescentEquiv f P.datum Q.datum

@[simp] theorem homDescentEquiv_val (r : P ⟶ Q) :
    (homDescentEquiv f P Q r).val = (restrictionFunctor (D := D) f).map r := rfl

end Positive.Output.Descent
end

/-! ## Object descent along a single étale surjection -/
namespace Bridge434.Cech.EtaleGlue
noncomputable section
open BaseChange
variable {S X A W V Y : Scheme.{0}} {D : Atlas S} {f : X ⟶ S} {p : A ⟶ X}
  {l : Datum (D.baseChange f) p}

/-- The pullback of the local object, using the canonical atlas comparison. -/
def along (l : Datum (D.baseChange f) p) (g : Y ⟶ X) {t : Y ⟶ S} (h : g ≫ f = t) :
    Datum (D.baseChange t) (pullback.fst g p) := h ▸ (l.baseChange g).toComposite

theorem along_obj (l : Datum (D.baseChange f) p) (g : Y ⟶ X) {t : Y ⟶ S} (h : g ≫ f = t) :
    (along l g h).obj ≫ uMap t D = pullback.snd g p ≫ l.obj ≫ uMap f D := by
  subst t
  change ((l.baseChange g).obj ≫ (compUIso f g D).hom) ≫ _ = _
  rw [Category.assoc, compU_map, Datum.baseChange_obj_map_assoc]

theorem along_transport (l : Datum (D.baseChange f) p) (g : Y ⟶ X) {t : Y ⟶ S}
    (h : g ≫ f = t) (x y : W ⟶ pullback g p) (k : x ≫ pullback.fst g p = y ≫ pullback.fst g p) :
    (along l g h).transport x y k ≫ rMap t D =
      l.transport (x ≫ pullback.snd g p) (y ≫ pullback.snd g p) (same_base g x y k) ≫ rMap f D := by
  subst t
  change (l.baseChange g).toComposite.transport x y k ≫ _ = _
  rw [Datum.toComposite_transport, Category.assoc, compR_map, ← Category.assoc,
    Datum.baseChange_transport]

/-- An actual isomorphism between the two presentations on `X ×[S] X`. -/
abbrev OverlapIso (l : Datum (D.baseChange f) p) :=
  CrossIso (along l (p1 f) (show p1 f ≫ f = base f from rfl))
    (along l (p2 f) (show p2 f ≫ f = base f from (p1_base f).symm))

variable (v : OverlapIso l)

def span (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) : W ⟶ pair f :=
  pullback.lift (x ≫ p) (y ≫ p) (by rw [Category.assoc, Category.assoc, h])

theorem span_fst (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) :
    span x y h ≫ p1 f = x ≫ p := pullback.lift_fst ..

theorem span_snd (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) :
    span x y h ≫ p2 f = y ≫ p := pullback.lift_snd ..

def chart₁ (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) : W ⟶ pullback (p1 f) p :=
  pullback.lift (span x y h) x (span_fst x y h)

def chart₂ (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) : W ⟶ pullback (p2 f) p :=
  pullback.lift (span x y h) y (span_snd x y h)

theorem chart_eq (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) :
    chart₁ x y h ≫ pullback.fst (p1 f) p = chart₂ x y h ≫ pullback.fst (p2 f) p := by
  rw [chart₁, chart₂, pullback.lift_fst, pullback.lift_fst]

/-- Evaluate the overlap isomorphism on any two lifts with the same image in `S`. -/
def transition (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) : W ⟶ D.R :=
  v.eval (chart₁ x y h) (chart₂ x y h) (chart_eq x y h) ≫ rMap (base f) D

@[reassoc] theorem transition_s (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) :
    transition v x y h ≫ D.s = x ≫ l.obj ≫ uMap f D := by
  rw [transition, Category.assoc, ← s_map, ← Category.assoc, CrossIso.eval_s,
    Category.assoc, along_obj, chart₁, pullback.lift_snd_assoc]

@[reassoc] theorem transition_t (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) :
    transition v x y h ≫ D.t = y ≫ l.obj ≫ uMap f D := by
  rw [transition, Category.assoc, ← t_map, ← Category.assoc, CrossIso.eval_t,
    Category.assoc, along_obj, chart₂, pullback.lift_snd_assoc]

theorem pre_transition (k : V ⟶ W) (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) :
    k ≫ transition v x y h = transition v (k ≫ x) (k ≫ y) (by simp only [Category.assoc, h]) := by
  have hs : k ≫ span x y h = span (p := p) (f := f) (k ≫ x) (k ≫ y) (by simp only [Category.assoc, h]) := by
    apply pullback.hom_ext <;> simp only [span, Category.assoc, pullback.lift_fst, pullback.lift_snd]
  have h₁ : k ≫ chart₁ x y h = chart₁ (p := p) (f := f) (k ≫ x) (k ≫ y) (by simp only [Category.assoc, h]) := by
    apply pullback.hom_ext <;> simp only [chart₁, Category.assoc, pullback.lift_fst, pullback.lift_snd, hs]
  have h₂ : k ≫ chart₂ x y h = chart₂ (p := p) (f := f) (k ≫ x) (k ≫ y) (by simp only [Category.assoc, h]) := by
    apply pullback.hom_ext <;> simp only [chart₂, Category.assoc, pullback.lift_fst, pullback.lift_snd, hs]
  simp only [transition, ← Category.assoc, CrossIso.pre_eval, h₁, h₂]

/-- The triple overlap equation evaluated on all test schemes and all lifts
into the local presenting cover. No diagonal or effectiveness hypothesis. -/
def Cocycle : Prop := ∀ {T : Scheme.{0}} (x y z : T ⟶ A)
    (h : x ≫ p ≫ f = y ≫ p ≫ f) (k : y ≫ p ≫ f = z ≫ p ≫ f),
    D.join (transition v x y h) (transition v y z k) (by rw [transition_t, transition_s]) =
      transition v x z (h.trans k)

variable [GroupoidLaws D] (c : Cocycle v)
include c in
theorem transition_refl (x : W ⟶ A) :
    transition v x x rfl = x ≫ l.obj ≫ uMap f D ≫ D.unit := by
  have k := c x x x rfl rfl
  refine (join_divide (D := D) (transition v x x rfl) (transition v x x rfl)
    (by rw [transition_t, transition_s])).symm.trans ?_
  refine (Atlas.divide_congr (D := D) (h' := rfl) k rfl).trans ?_
  rw [Atlas.divide, GroupoidLaws.inverse, transition_s_assoc]

/-- The glued datum uses the composite cover `A ⟶ X ⟶ S`. -/
def glue (c : Cocycle v) : Datum D (p ≫ f) where
  obj := l.obj ≫ uMap f D
  «over» := by
    have h : uMap f D ≫ D.p = (D.baseChange f).p ≫ f := pullback.condition.symm
    rw [Category.assoc, h, ← Category.assoc, l.over]
  arrow := transition v (p1 (p ≫ f)) (p2 (p ≫ f)) (p1_base _)
  source := transition_s ..
  target := transition_t ..
  identity := by
    simp only [pre_transition, diag_p1, diag_p2, transition_refl v c, Category.id_comp,
      Category.assoc]
  cocycle := by
    simp only [pre_transition, p12_p1, p12_p2, p23_p1, p23_p2, p13_p1, p13_p2]
    exact c _ _ _ _ _

theorem glue_transport (c : Cocycle v) (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) :
    (glue v c).transport x y h = transition v x y h := by
  simp only [Datum.transport, glue, pre_transition, p1, p2, pullback.lift_fst, pullback.lift_snd]

/-- Naturality of the overlap arrow recovers the original local transport
on pairs lying over a single point of `X`. -/
theorem transition_local (c : Cocycle v) (x y : W ⟶ A) (k : x ≫ p = y ≫ p) :
    transition v x y (by rw [← Category.assoc, k, Category.assoc]) =
      l.transport x y k ≫ rMap f D := by
  have h : x ≫ p ≫ f = y ≫ p ≫ f := by rw [← Category.assoc, k, Category.assoc]
  have he : span (p := p) (f := f) x x rfl = span x y h := by
    apply pullback.hom_ext <;> simp only [span, pullback.lift_fst, pullback.lift_snd, k]
  have hx : chart₁ (p := p) (f := f) x x rfl = chart₁ x y h := by
    apply pullback.hom_ext <;> simp only [chart₁, pullback.lift_fst, pullback.lift_snd, he]
  have eq := v.square (chart₁ x x (p := p) (f := f) rfl) (chart₁ x y h)
    (chart₂ x x (p := p) (f := f) rfl) (chart₂ x y h) (chart_eq x x rfl) (chart_eq x y h)
    (by rw [hx])
  have eq' := congrArg (· ≫ rMap (base f) D) eq
  simp only [join_map, along_transport, chart₁, chart₂, pullback.lift_snd] at eq'
  have hr := transition_refl v c x
  unfold transition chart₁ chart₂ at hr
  have hl : l.transport x x rfl ≫ rMap f D = x ≫ l.obj ≫ uMap f D ≫ D.unit := by
    simp only [Datum.transport_refl, Category.assoc, unit_map]
  refine Eq.trans (GroupoidLaws.left (D := D) (transition v x y h)).symm ?_
  refine Eq.trans ?_ (eq'.trans ?_)
  · apply Datum.join_congr (D := D) _ rfl
    rw [transition_s_assoc, hl]
  refine Eq.trans ?_ (GroupoidLaws.left (D := D) (l.transport x y k ≫ rMap f D))
  apply Datum.join_congr (D := D) _ rfl
  rw [hr, Category.assoc, ← s_map_assoc, Datum.transport_s_assoc]

/-- A refinement preserving objects and transport gives a cross isomorphism. -/
def refinement {B : Scheme.{0}} {a : A ⟶ S} {b : B ⟶ S}
    (d : Datum D a) (e : Datum D b) (g : B ⟶ A) (hg : g ≫ a = b)
    (ho : g ≫ d.obj = e.obj)
    (he : ∀ {T : Scheme.{0}} (x y : T ⟶ B) (h : x ≫ b = y ≫ b),
      e.transport x y h = d.transport (x ≫ g) (y ≫ g) (by simp only [Category.assoc, hg, h])) :
    CrossIso d e where
  arrow := d.transport (pullback.fst a b) (pullback.snd a b ≫ g)
    (by rw [Category.assoc, hg, pullback.condition])
  source := d.transport_s ..
  target := by rw [Datum.transport_t, Category.assoc, ho]
  natural i j h := by
    simp only [CrossSquare, CrossLeft, CrossRight, Datum.pre_transport, he, Category.assoc,
      Datum.transport_comp]

/-- The local cover maps into the pulled-back composite cover by its graph. -/
def graph (f : X ⟶ S) (p : A ⟶ X) : A ⟶ pullback f (p ≫ f) :=
  pullback.lift p (𝟙 A) (by rw [Category.id_comp])

/-- The pullback of the glued datum is isomorphic to the given local datum. -/
def comparison (c : Cocycle v) : CrossIso ((glue v c).baseChange f) l := by
  refine refinement _ _ (graph f p) (pullback.lift_fst ..) ?_ ?_
  · apply obj_ext f D
    · rw [Category.assoc, Datum.over, l.over, graph, pullback.lift_fst]
    · rw [Category.assoc, Datum.baseChange_obj_map, graph, pullback.lift_snd_assoc, Category.id_comp]
      rfl
  · intro T x y h
    apply arrow_ext f D
    · rw [← s_base, Datum.transport_s_assoc, Datum.transport_s_assoc, Category.assoc,
        Datum.over, Datum.over, graph, pullback.lift_fst]
    · rw [Datum.baseChange_transport]
      simp only [graph, Category.assoc, pullback.lift_snd, Category.comp_id, glue_transport]
      exact (transition_local v c x y h).symm

/-- Formula for the comparison on *every* pair of lifts over `S`: keep the
second `X`-coordinate and use the first lift as the global chart. -/
theorem comparison_eval (c : Cocycle v) (x y : W ⟶ A) (h : x ≫ p ≫ f = y ≫ p ≫ f) :
    (comparison v c).eval (pullback.lift (y ≫ p) x (show (y ≫ p) ≫ f = x ≫ p ≫ f by
      rw [Category.assoc, h])) y (pullback.lift_fst ..) ≫ rMap f D = transition v x y h := by
  simp only [comparison, refinement, CrossIso.eval, Datum.pre_transport, pullback.lift_fst,
    pullback.lift_snd_assoc, Datum.baseChange_transport, pullback.lift_snd, graph,
    Category.assoc, Category.comp_id, glue_transport]

variable {B : Scheme.{0}} {b : B ⟶ S} {d : Datum D b}

/-- Evaluate a comparison from a global presentation on the local chart. -/
def component (i : CrossIso (d.baseChange f) l) (x : W ⟶ B) (y : W ⟶ A)
    (h : x ≫ b = y ≫ p ≫ f) : W ⟶ D.R :=
  i.eval (pullback.lift (y ≫ p) x (show (y ≫ p) ≫ f = x ≫ b by rw [Category.assoc, h]))
    y (pullback.lift_fst ..) ≫ rMap f D

omit [GroupoidLaws D] in
theorem component_t (i : CrossIso (d.baseChange f) l) (x : W ⟶ B) (y : W ⟶ A)
    (h : x ≫ b = y ≫ p ≫ f) : component i x y h ≫ D.t = y ≫ l.obj ≫ uMap f D := by
  rw [component, Category.assoc, ← t_map, ← Category.assoc, CrossIso.eval_t, Category.assoc]

/-- For each lift to the global chart the two local comparisons differ by
exactly the specified overlap isomorphism. -/
def Compatible (i : CrossIso (d.baseChange f) l) : Prop :=
  ∀ {T : Scheme.{0}} (x : T ⟶ B) (y z : T ⟶ A) (h : x ≫ b = y ≫ p ≫ f)
    (k : y ≫ p ≫ f = z ≫ p ≫ f),
    D.join (component i x y h) (transition v y z k) (by rw [component_t, transition_s]) =
      component i x z (h.trans k)

theorem comparison_compatible (c : Cocycle v) : Compatible v (comparison v c) := by
  intro T x y z h k
  refine Eq.trans ?_ (comparison_eval v c x z (h.trans k)).symm
  refine Eq.trans ?_ (c x y z h k)
  exact Datum.join_congr (D := D) (comparison_eval v c x y h) rfl

private theorem cancel_join {r s t : W ⟶ D.R} (hs : r ≫ D.t = s ≫ D.s)
    (ht : r ≫ D.t = t ≫ D.s) (e : D.join r s hs = D.join r t ht) : s = t := by
  refine (crossRatio_of_join (D := D) r s hs).symm.trans ?_
  refine Eq.trans ?_ (crossRatio_of_join (D := D) r t ht)
  exact Datum.join_congr (D := D) rfl e

/-- Necessity can be tested after pulling the global chart back to the test scheme. -/
theorem cocycle_of_compatible [Etale b] [Surjective b] (i : CrossIso (d.baseChange f) l)
    (hi : Compatible v i) : Cocycle v := by
  intro T x y z h k
  let q := pullback.fst (x ≫ p ≫ f) b
  let w := pullback.snd (x ≫ p ≫ f) b
  have hw : w ≫ b = (q ≫ x) ≫ p ≫ f := by rw [Category.assoc]; exact pullback.condition.symm
  have u : (q ≫ x) ≫ p ≫ f = (q ≫ y) ≫ p ≫ f := by simp only [Category.assoc, h]
  have t : (q ≫ y) ≫ p ≫ f = (q ≫ z) ≫ p ≫ f := by simp only [Category.assoc, k]
  apply (cancel_epi q).mp
  simp only [Atlas.pre_join, pre_transition]
  apply cancel_join (D := D) (r := component i w (q ≫ x) hw)
    (by rw [component_t, Atlas.join_s, transition_s]) (by rw [component_t, transition_s])
  refine Eq.trans (GroupoidLaws.assoc (D := D) _ _ _ (by rw [component_t, transition_s])
    (by rw [transition_t, transition_s])).symm ?_
  refine Eq.trans ?_ (hi w _ _ hw (u.trans t)).symm
  refine Eq.trans ?_ (hi w _ _ (hw.trans u) t)
  exact Datum.join_congr (D := D) (hi w _ _ hw u) rfl

end
end Bridge434.Cech.EtaleGlue

namespace Positive.Output.Descent
open Bridge434.Cech Bridge434.Cech.EtaleGlue
noncomputable section
variable {S X : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {f : X ⟶ S} [Etale f] [Surjective f] (L : Descent (D.baseChange f))
  (v : OverlapIso L.datum) (c : Cocycle v)

/-- Effective descent using the original local chart with its composite cover. -/
def glueObject : Descent D := ⟨L.V, L.p ≫ f, glue v c⟩

def glueObjectIso : (glueObject L v c).pull f ≅ L :=
  crossIsoEquivIso _ _ (comparison v c)

include c in
theorem effectiveDescent : ∃ P : Descent D, Nonempty ((restrictionFunctor (D := D) f).obj P ≅ L) :=
  ⟨glueObject L v c, ⟨glueObjectIso L v c⟩⟩

/-- A specified overlap isomorphism is effective exactly when its triple
compatibility holds. The witness includes the isomorphism and its equation. -/
theorem cocycle_iff_effective : Cocycle v ↔
    ∃ (P : Descent D) (i : P.pull f ≅ L), Compatible v (d := P.datum) i.hom := by
  constructor
  · intro h
    exact ⟨glueObject L v h, glueObjectIso L v h, comparison_compatible v h⟩
  · rintro ⟨P, i, hi⟩
    exact cocycle_of_compatible v (d := P.datum) i.hom hi

end
end Positive.Output.Descent

#print axioms Bridge434.Cech.CrossIso.overlap_eq_iff_existsUnique
#print axioms Positive.Output.Descent.hom_existsUnique
#print axioms Positive.Output.Descent.homDescentEquiv
#print axioms Bridge434.Cech.EtaleGlue.comparison_eval
#print axioms Positive.Output.Descent.effectiveDescent
#print axioms Positive.Output.Descent.cocycle_iff_effective
