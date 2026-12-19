import GenericIsomorphism

/-!
# Base change of Čech presentations and their isomorphisms

The atlas, its arrows and the presenting cover are all pulled back to `X`.
The comparison of isomorphisms is geometric: it uses the canonical pullback
square for the common refinement. Only the final extension across the base
uses the integral lifting property.
-/

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false

variable {S A B X W : Scheme.{0}} {f : X ⟶ S} {D : Atlas S}
  {a : A ⟶ S} {b : B ⟶ S}

namespace BaseChange

variable (f a b)

/-- The common refinement of the two covers after base change. -/
abbrev overlap := pullback (pullback.fst f a) (pullback.fst f b)
abbrev left := pullback.fst (pullback.fst f a) (pullback.fst f b)
abbrev right := pullback.snd (pullback.fst f a) (pullback.fst f b)
abbrev point := left f a b ≫ pullback.fst f a

/-- Forget the common `X`-coordinate. -/
def forget : overlap f a b ⟶ pullback a b :=
  pullback.lift (left f a b ≫ pullback.snd f a) (right f a b ≫ pullback.snd f b)
    (by rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition]
        exact pullback.condition_assoc f)

@[reassoc] theorem forget_fst : forget f a b ≫ pullback.fst a b =
    left f a b ≫ pullback.snd f a := pullback.lift_fst ..

@[reassoc] theorem forget_snd : forget f a b ≫ pullback.snd a b =
    right f a b ≫ pullback.snd f b := pullback.lift_snd ..

/-- The overlap over `X` is canonically the restriction of the overlap over `S`. -/
theorem overlap_isPullback :
    IsPullback (point f a b) (forget f a b) f (pullback.fst a b ≫ a) := by
  refine IsPullback.paste_horiz ?_ (IsPullback.of_hasPullback f a)
  refine IsPullback.of_bot ?_ (forget_fst f a b).symm (IsPullback.of_hasPullback a b)
  rw [forget_snd, ← pullback.condition]
  exact (IsPullback.of_hasPullback (pullback.fst f a) (pullback.fst f b)).paste_vert
    (IsPullback.of_hasPullback f b)

def overlapIso : overlap f a b ≅ pullback f (pullback.fst a b ≫ a) :=
  (overlap_isPullback f a b).isoPullback

@[reassoc] theorem hom_point : (overlapIso f a b).hom ≫ pullback.fst f (pullback.fst a b ≫ a) =
    point f a b := (overlap_isPullback f a b).isoPullback_hom_fst

@[reassoc] theorem hom_forget : (overlapIso f a b).hom ≫ pullback.snd f (pullback.fst a b ≫ a) =
    forget f a b := (overlap_isPullback f a b).isoPullback_hom_snd

@[reassoc] theorem inv_point : (overlapIso f a b).inv ≫ point f a b =
    pullback.fst f (pullback.fst a b ≫ a) := (overlap_isPullback f a b).isoPullback_inv_fst

@[reassoc] theorem inv_forget : (overlapIso f a b).inv ≫ forget f a b =
    pullback.snd f (pullback.fst a b ≫ a) := (overlap_isPullback f a b).isoPullback_inv_snd

variable {a b}

theorem restrict_isPullback (g : A ⟶ B) (h : g ≫ b = a) :
    IsPullback (restrictMap f g h) (pullback.snd f a) (pullback.snd f b) g := by
  refine IsPullback.of_right ?_ (restrictMap_snd f g h) (IsPullback.of_hasPullback f b)
  rw [restrictMap_fst, h]
  exact IsPullback.of_hasPullback f a

variable (D)

abbrev source := restrictMap f (p := D.s ≫ D.p) (q := D.p) D.s rfl
abbrev target := restrictMap f (p := D.s ≫ D.p) (q := D.p) D.t D.over.symm

theorem over : source f D ≫ pullback.fst f D.p = target f D ≫ pullback.fst f D.p := by
  rw [source, target, restrictMap_fst, restrictMap_fst]

/-- The finite diagonal of the atlas pulls back along the map of overlaps. -/
theorem diagonal_isPullback :
    IsPullback (pullback.lift (source f D) (target f D) (over f D))
      (pullback.snd f (D.s ≫ D.p)) (forget f D.p D.p) (pullback.lift D.s D.t D.over) := by
  refine IsPullback.of_right ?_ ?_ (overlap_isPullback f D.p D.p)
  · simp only [point, left, pullback.lift_fst_assoc, source, restrictMap_fst]
    exact IsPullback.of_hasPullback f (D.s ≫ D.p)
  · apply pullback.hom_ext
    · rw [Category.assoc, forget_fst, Category.assoc, pullback.lift_fst]
      exact (pullback.lift_fst_assoc ..).trans (restrictMap_snd ..)
    · rw [Category.assoc, forget_snd, Category.assoc, pullback.lift_snd]
      exact (pullback.lift_snd_assoc ..).trans (restrictMap_snd ..)

abbrev first := pullback.fst (target f D) (source f D)
abbrev second := pullback.snd (target f D) (source f D)

theorem composable {i j : W ⟶ pullback f (D.s ≫ D.p)}
    (h : i ≫ target f D = j ≫ source f D) :
    (i ≫ pullback.snd f (D.s ≫ D.p)) ≫ D.t = (j ≫ pullback.snd f (D.s ≫ D.p)) ≫ D.s := by
  simpa only [Category.assoc, target, source, restrictMap_snd] using
    congrArg (fun k => k ≫ pullback.snd f D.p) h

/-- Compose upstairs using the same `X`-coordinate and composition downstairs. -/
def mul : pullback (target f D) (source f D) ⟶ pullback f (D.s ≫ D.p) :=
  pullback.lift (first f D ≫ pullback.fst f (D.s ≫ D.p))
    (D.join (first f D ≫ pullback.snd f (D.s ≫ D.p))
      (second f D ≫ pullback.snd f (D.s ≫ D.p)) (composable f D pullback.condition))
    (by rw [Category.assoc, pullback.condition, Atlas.join_s_assoc, Category.assoc])

theorem mul_s : mul f D ≫ source f D = first f D ≫ source f D := by
  apply pullback.hom_ext <;>
    simp only [Category.assoc, source, restrictMap_fst, restrictMap_snd, mul,
      pullback.lift_fst, pullback.lift_snd_assoc, Atlas.join_s, first]

theorem mul_t : mul f D ≫ target f D = second f D ≫ target f D := by
  apply pullback.hom_ext
  · simp only [Category.assoc, target, restrictMap_fst, mul, pullback.lift_fst]
    simpa only [first, second, target, source, Category.assoc, restrictMap_fst] using
      (pullback.condition_assoc (f := target f D) (g := source f D) (pullback.fst f D.p))
  · simp only [Category.assoc, target, restrictMap_snd, mul, pullback.lift_snd_assoc,
      Atlas.join_t, second]

end BaseChange
open BaseChange

/-- Change both schemes of the atlas, including its finite diagonal and étale legs. -/
def Atlas.baseChange (D : Atlas S) (f : X ⟶ S) : Atlas X where
  U := pullback f D.p
  R := pullback f (D.s ≫ D.p)
  p := pullback.fst f D.p
  s := source f D
  t := target f D
  over := BaseChange.over f D
  finite := MorphismProperty.of_isPullback (P := @IsFinite) (diagonal_isPullback f D).flip D.finite
  sourceEtale := MorphismProperty.of_isPullback (P := @Etale)
    (restrict_isPullback f D.s (a := D.s ≫ D.p) (b := D.p) rfl).flip D.sourceEtale
  targetEtale := MorphismProperty.of_isPullback (P := @Etale)
    (restrict_isPullback f D.t D.over.symm).flip D.targetEtale
  unit := restrictMap f D.unit (by rw [D.unit_s_assoc])
  inv := restrictMap f D.inv (by rw [D.inv_s_assoc, ← D.over])
  unit_s := by
    apply pullback.hom_ext <;> simp [source, restrictMap_fst, restrictMap_snd]
  unit_t := by
    apply pullback.hom_ext <;> simp [target, restrictMap_fst, restrictMap_snd]
  inv_s := by
    apply pullback.hom_ext <;> simp [source, target, restrictMap_fst, restrictMap_snd]
  inv_t := by
    apply pullback.hom_ext <;> simp [source, target, restrictMap_fst, restrictMap_snd]
  mul := BaseChange.mul f D
  mul_s := BaseChange.mul_s f D
  mul_t := BaseChange.mul_t f D

namespace BaseChange
variable (f D)

/-- The two coordinates of an arrow in the pulled-back groupoid. -/
def rBase : (D.baseChange f).R ⟶ X := pullback.fst f (D.s ≫ D.p)
def rMap : (D.baseChange f).R ⟶ D.R := pullback.snd f (D.s ≫ D.p)
def uMap : (D.baseChange f).U ⟶ D.U := pullback.snd f D.p

theorem arrow_ext {i j : W ⟶ (D.baseChange f).R}
    (h : i ≫ rBase f D = j ≫ rBase f D) (k : i ≫ rMap f D = j ≫ rMap f D) : i = j :=
  pullback.hom_ext h k

theorem obj_ext {i j : W ⟶ (D.baseChange f).U}
    (h : i ≫ (D.baseChange f).p = j ≫ (D.baseChange f).p)
    (k : i ≫ uMap f D = j ≫ uMap f D) : i = j := pullback.hom_ext h k

@[reassoc] theorem s_base : (D.baseChange f).s ≫ (D.baseChange f).p = rBase f D :=
  restrictMap_fst f (p := D.s ≫ D.p) (q := D.p) D.s rfl
@[reassoc] theorem t_base : (D.baseChange f).t ≫ (D.baseChange f).p = rBase f D :=
  restrictMap_fst f D.t D.over.symm
@[reassoc] theorem s_map : (D.baseChange f).s ≫ uMap f D = rMap f D ≫ D.s :=
  restrictMap_snd f (p := D.s ≫ D.p) (q := D.p) D.s rfl
@[reassoc] theorem t_map : (D.baseChange f).t ≫ uMap f D = rMap f D ≫ D.t :=
  restrictMap_snd f D.t D.over.symm

@[reassoc] theorem unit_base : (D.baseChange f).unit ≫ rBase f D = (D.baseChange f).p := by
  rw [← s_base, Atlas.unit_s_assoc]
@[reassoc] theorem inv_base : (D.baseChange f).inv ≫ rBase f D = rBase f D := by
  rw [← s_base, Atlas.inv_s_assoc, Atlas.over]
@[reassoc] theorem unit_map : (D.baseChange f).unit ≫ rMap f D = uMap f D ≫ D.unit :=
  restrictMap_snd f (p := D.p) (q := D.s ≫ D.p) D.unit (by rw [D.unit_s_assoc])
@[reassoc] theorem inv_map : (D.baseChange f).inv ≫ rMap f D = rMap f D ≫ D.inv :=
  restrictMap_snd f (p := D.s ≫ D.p) (q := D.s ≫ D.p) D.inv (by rw [D.inv_s_assoc, ← D.over])

@[reassoc] theorem join_base (i j : W ⟶ (D.baseChange f).R)
    (h : i ≫ (D.baseChange f).t = j ≫ (D.baseChange f).s) :
    (D.baseChange f).join i j h ≫ rBase f D = i ≫ rBase f D := by
  rw [← s_base, Atlas.join_s_assoc]

/-- Composition projects to composition, including the matching of endpoints. -/
theorem join_map (i j : W ⟶ (D.baseChange f).R)
    (h : i ≫ (D.baseChange f).t = j ≫ (D.baseChange f).s) :
    (D.baseChange f).join i j h ≫ rMap f D =
      D.join (i ≫ rMap f D) (j ≫ rMap f D) (composable f D h) := by
  change (pullback.lift i j h ≫ mul f D) ≫ pullback.snd f (D.s ≫ D.p) = _
  rw [Category.assoc, mul, pullback.lift_snd, D.pre_join]
  exact Datum.join_congr (D := D) (pullback.lift_fst_assoc ..) (pullback.lift_snd_assoc ..)

end BaseChange

/-- No new groupoid laws have to be supplied on the fibre. -/
instance Atlas.baseChange_groupoid (D : Atlas S) (f : X ⟶ S) [GroupoidLaws D] :
    GroupoidLaws (D.baseChange f) where
  left i := by
    apply arrow_ext f D
    · simp only [join_base, Category.assoc, unit_base, s_base]
    · simpa only [join_map, Category.assoc, unit_map, s_map_assoc] using
        (GroupoidLaws.left (D := D) (i ≫ rMap f D))
  right i := by
    apply arrow_ext f D
    · rw [join_base]
    · simpa only [join_map, Category.assoc, unit_map, t_map_assoc] using
        (GroupoidLaws.right (D := D) (i ≫ rMap f D))
  inverse i := by
    apply arrow_ext f D
    · simp only [join_base, Category.assoc, unit_base, s_base]
    · simpa only [join_map, Category.assoc, inv_map, unit_map, s_map_assoc] using
        (GroupoidLaws.inverse (D := D) (i ≫ rMap f D))
  inverse' i := by
    apply arrow_ext f D
    · simp only [join_base, Category.assoc, unit_base, inv_base, t_base]
    · simpa only [join_map, Category.assoc, inv_map, unit_map, t_map_assoc] using
        (GroupoidLaws.inverse' (D := D) (i ≫ rMap f D))
  assoc i j k h l := by
    apply arrow_ext f D
    · simp only [join_base]
    · simpa only [join_map] using (GroupoidLaws.assoc (D := D)
        (i ≫ rMap f D) (j ≫ rMap f D) (k ≫ rMap f D) (composable f D h) (composable f D l))

namespace BaseChange
variable (f) (d : Datum D a)

/-- A pair of lifts over `X` gives a pair of lifts over `S`. -/
theorem same_base (i j : W ⟶ pullback f a) (h : i ≫ pullback.fst f a = j ≫ pullback.fst f a) :
    (i ≫ pullback.snd f a) ≫ a = (j ≫ pullback.snd f a) ≫ a := by
  rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, h, Category.assoc]

def obj : pullback f a ⟶ (D.baseChange f).U := restrictMap f d.obj d.over

@[reassoc] theorem obj_base : obj f d ≫ (D.baseChange f).p = pullback.fst f a :=
  restrictMap_fst f d.obj d.over
@[reassoc] theorem obj_map : obj f d ≫ uMap f D = pullback.snd f a ≫ d.obj :=
  restrictMap_snd f d.obj d.over

/-- The arrow really lives on the pair over `X`. -/
def arrow : pair (pullback.fst f a) ⟶ (D.baseChange f).R :=
  pullback.lift (base (pullback.fst f a))
    (d.transport (p1 (pullback.fst f a) ≫ pullback.snd f a)
      (p2 (pullback.fst f a) ≫ pullback.snd f a) (same_base f _ _ (p1_base _)))
    (by rw [Datum.transport_s_assoc, Category.assoc, d.over, Category.assoc, pullback.condition]
        rfl)

@[reassoc] theorem arrow_base : arrow f d ≫ rBase f D = p1 (pullback.fst f a) ≫ pullback.fst f a :=
  pullback.lift_fst ..

theorem arrow_map : arrow f d ≫ rMap f D =
    d.transport (p1 (pullback.fst f a) ≫ pullback.snd f a)
      (p2 (pullback.fst f a) ≫ pullback.snd f a) (same_base f _ _ (p1_base _)) :=
  pullback.lift_snd ..

theorem arrow_source : arrow f d ≫ (D.baseChange f).s = p1 (pullback.fst f a) ≫ obj f d := by
  apply obj_ext f D
  · rw [Category.assoc, s_base, arrow_base, Category.assoc, obj_base]
  · rw [Category.assoc, s_map, ← Category.assoc, arrow_map, Datum.transport_s,
      Category.assoc, Category.assoc, obj_map]

theorem arrow_target : arrow f d ≫ (D.baseChange f).t = p2 (pullback.fst f a) ≫ obj f d := by
  apply obj_ext f D
  · rw [Category.assoc, t_base, arrow_base, p1_base, Category.assoc, obj_base]
  · rw [Category.assoc, t_map, ← Category.assoc, arrow_map, Datum.transport_t,
      Category.assoc, Category.assoc, obj_map]

end BaseChange

/-- Restriction of an actual Čech datum, with the diagonal and all three faces
of the cocycle taken over the new base. -/
def Datum.baseChange (d : Datum D a) (f : X ⟶ S) : Datum (D.baseChange f) (pullback.fst f a) where
  obj := BaseChange.obj f d
  over := obj_base f d
  arrow := BaseChange.arrow f d
  source := arrow_source f d
  target := arrow_target f d
  identity := by
    apply arrow_ext f D
    · simp only [Category.assoc, arrow_base, diag_p1_assoc, unit_base, obj_base]
    · simp only [Category.assoc, arrow_map, Datum.pre_transport, diag_p1_assoc, diag_p2_assoc,
        Datum.transport_refl, unit_map, obj_map_assoc]
  cocycle := by
    apply arrow_ext f D
    · simp only [join_base, Category.assoc, arrow_base, p12_p1_assoc, p13_p1_assoc]
    · simp only [join_map, Category.assoc, arrow_map, Datum.pre_transport, p12_p1_assoc,
        p12_p2_assoc, p23_p1_assoc, p23_p2_assoc, p13_p1_assoc, p13_p2_assoc]
      exact d.transport_comp _ _ _ _ _

variable (d : Datum D a) (e : Datum D b)

@[reassoc] theorem Datum.baseChange_obj_map (f : X ⟶ S) :
    (d.baseChange f).obj ≫ uMap f D = pullback.snd f a ≫ d.obj := obj_map f d

/-- Transport for the restricted datum projects to the original transport. -/
theorem Datum.baseChange_transport (f : X ⟶ S) (i j : W ⟶ pullback f a)
    (h : i ≫ pullback.fst f a = j ≫ pullback.fst f a) :
    (d.baseChange f).transport i j h ≫ rMap f D =
      d.transport (i ≫ pullback.snd f a) (j ≫ pullback.snd f a) (same_base f i j h) := by
  change (pullback.lift i j h ≫ BaseChange.arrow f d) ≫ rMap f D = _
  simp only [Category.assoc, arrow_map, Datum.pre_transport, p1, p2,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc]

/-- In particular the new presentation is by an étale surjection whenever the old one is. -/
theorem baseChange_cover (f : X ⟶ S) (a : A ⟶ S) [Etale a] [Surjective a] :
    Etale (pullback.fst f a) ∧ Surjective (pullback.fst f a) := ⟨inferInstance, inferInstance⟩

namespace BaseChange

variable {d e}

/-- An arrow with the prescribed source already has its `X`-coordinate fixed. -/
theorem cross_base (r : overlap f a b ⟶ (D.baseChange f).R)
    (hs : r ≫ (D.baseChange f).s = left f a b ≫ (d.baseChange f).obj) :
    r ≫ rBase f D = point f a b := by
  rw [← s_base, ← Category.assoc, hs, Category.assoc, Datum.over]

private theorem join_eq_iff {i j k l : W ⟶ D.R}
    {h : i ≫ D.t = j ≫ D.s} {h' : k ≫ D.t = l ≫ D.s} :
    D.join i j h = D.join k l h' ↔ ∃ h₁ h₂, D.join i j h₁ = D.join k l h₂ := by
  exact ⟨fun e => ⟨h, h', e⟩, by rintro ⟨_, _, e⟩; exact e⟩

theorem test_over (i : W ⟶ overlap f a b) :
    (i ≫ point f a b) ≫ f = (i ≫ forget f a b) ≫ pullback.fst a b ≫ a := by
  rw [Category.assoc, (overlap_isPullback f a b).w, Category.assoc i (forget f a b)]

theorem test_lift (i : W ⟶ overlap f a b) (g : W ⟶ X) (h : g = i ≫ point f a b) :
    pullback.lift g (i ≫ forget f a b) (show g ≫ f = (i ≫ forget f a b) ≫ pullback.fst a b ≫ a
      by rw [h]; exact test_over i) = i ≫ (overlapIso f a b).hom := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, hom_point, h]
  · rw [pullback.lift_snd, Category.assoc, hom_forget]

/-- The square on any two test points of the new overlap is equivalent to the
relative square on their images. The two arrows need only agree under projection. -/
theorem crossSquare_iff (r : overlap f a b ⟶ (D.baseChange f).R)
    (hs : r ≫ (D.baseChange f).s = left f a b ≫ (d.baseChange f).obj)
    (ht : r ≫ (D.baseChange f).t = right f a b ≫ (e.baseChange f).obj)
    (v : pullback f (pullback.fst a b ≫ a) ⟶ D.R)
    (hv : r ≫ rMap f D = (overlapIso f a b).hom ≫ v)
    (i j : W ⟶ overlap f a b) (h : i ≫ point f a b = j ≫ point f a b) :
    CrossSquare (d.baseChange f) (e.baseChange f) r hs ht i j h ↔
      RelativeSquare f d e v (i ≫ point f a b) (i ≫ forget f a b) (j ≫ forget f a b)
        (test_over i) (by rw [h]; exact test_over j) := by
  have hb : CrossLeft (d.baseChange f) (e.baseChange f) r hs ht i j h ≫ rBase f D =
      CrossRight (d.baseChange f) (e.baseChange f) r hs ht i j h ≫ rBase f D := by
    unfold CrossLeft CrossRight
    rw [join_base, join_base, Category.assoc, cross_base r hs, ← s_base,
      Datum.transport_s_assoc, Category.assoc, Datum.over]
  have proj : ∀ {x y : W ⟶ (D.baseChange f).R}, x ≫ rBase f D = y ≫ rBase f D →
      (x = y ↔ x ≫ rMap f D = y ≫ rMap f D) :=
    fun h₀ => ⟨fun u => by rw [u], arrow_ext f D h₀⟩
  rw [CrossSquare, proj hb, CrossLeft, CrossRight, join_map, join_map, join_eq_iff (D := D)]
  simp only [RelativeSquare, Datum.baseChange_transport, Category.assoc, hv,
    test_lift i _ rfl, test_lift j _ h, forget_fst, forget_snd, left, right]

/-- Passing between the two descriptions preserves and reflects naturality. -/
theorem natural_iff (r : overlap f a b ⟶ (D.baseChange f).R)
    (hs : r ≫ (D.baseChange f).s = left f a b ≫ (d.baseChange f).obj)
    (ht : r ≫ (D.baseChange f).t = right f a b ≫ (e.baseChange f).obj)
    (v : pullback f (pullback.fst a b ≫ a) ⟶ D.R)
    (hv : r ≫ rMap f D = (overlapIso f a b).hom ≫ v) :
    (∀ {V : Scheme.{0}} (i j : V ⟶ overlap f a b) (h : i ≫ point f a b = j ≫ point f a b),
      CrossSquare (d.baseChange f) (e.baseChange f) r hs ht i j h) ↔
    (∀ {V : Scheme.{0}} (g : V ⟶ X) (i j : V ⟶ pullback a b)
      (hi : g ≫ f = i ≫ pullback.fst a b ≫ a) (hj : g ≫ f = j ≫ pullback.fst a b ≫ a),
      RelativeSquare f d e v g i j hi hj) := by
  constructor
  · intro hn V g i j hi hj
    let p := overlap_isPullback f a b
    let x := p.lift g i hi
    let y := p.lift g j hj
    have hx : x ≫ point f a b = g := p.lift_fst ..
    have hy : y ≫ point f a b = g := p.lift_fst ..
    have xi : x ≫ forget f a b = i := p.lift_snd ..
    have yj : y ≫ forget f a b = j := p.lift_snd ..
    have h := hx.trans hy.symm
    simpa only [hx, xi, yj] using (crossSquare_iff r hs ht v hv x y h).mp (hn x y h)
  · intro hn V i j h
    exact (crossSquare_iff r hs ht v hv i j h).mpr (hn _ _ _ _ _)

end BaseChange
variable {d e}

/-- Forget the `X`-coordinate of a cross isomorphism after identifying the overlaps. -/
def CrossIso.toRelative (r : CrossIso (d.baseChange f) (e.baseChange f)) : RelativeIso f d e where
  arrow := (overlapIso f a b).inv ≫ r.arrow ≫ rMap f D
  source := by
    rw [Category.assoc, Category.assoc, ← s_map, ← Category.assoc r.arrow, r.source,
      Category.assoc, Datum.baseChange_obj_map]
    exact (congrArg (fun k => (overlapIso f a b).inv ≫ k) (forget_fst_assoc f a b d.obj).symm).trans
      (inv_forget_assoc f a b _)
  target := by
    rw [Category.assoc, Category.assoc, ← t_map, ← Category.assoc r.arrow, r.target,
      Category.assoc, Datum.baseChange_obj_map]
    exact (congrArg (fun k => (overlapIso f a b).inv ≫ k) (forget_snd_assoc f a b e.obj).symm).trans
      (inv_forget_assoc f a b _)
  natural := (natural_iff r.arrow r.source r.target _ (by rw [Iso.hom_inv_id_assoc])).mp r.natural

namespace RelativeIso
variable (v : RelativeIso f d e)

/-- The unique lift with the common `X`-coordinate. -/
def liftedArrow : overlap f a b ⟶ (D.baseChange f).R :=
  pullback.lift (point f a b) ((overlapIso f a b).hom ≫ v.arrow)
    (by rw [Category.assoc (overlapIso f a b).hom, ← Category.assoc v.arrow, v.source,
          Category.assoc (pullback.snd f _), Category.assoc (pullback.fst a b), d.over,
          hom_forget_assoc, (overlap_isPullback f a b).w])

theorem lifted_base : v.liftedArrow ≫ rBase f D = point f a b := pullback.lift_fst ..

theorem lifted_map : v.liftedArrow ≫ rMap f D = (overlapIso f a b).hom ≫ v.arrow :=
  pullback.lift_snd ..

theorem lifted_source : v.liftedArrow ≫ (D.baseChange f).s = left f a b ≫ (d.baseChange f).obj := by
  apply obj_ext f D
  · rw [Category.assoc, s_base, lifted_base, Category.assoc, Datum.over]
  · rw [Category.assoc, s_map, ← Category.assoc, lifted_map, Category.assoc, v.source,
      hom_forget_assoc, forget_fst_assoc, Category.assoc, Datum.baseChange_obj_map]

theorem lifted_target : v.liftedArrow ≫ (D.baseChange f).t = right f a b ≫ (e.baseChange f).obj := by
  apply obj_ext f D
  · rw [Category.assoc, t_base, lifted_base, Category.assoc, Datum.over]
    exact pullback.condition
  · rw [Category.assoc, t_map, ← Category.assoc, lifted_map, Category.assoc, v.target,
      hom_forget_assoc, forget_snd_assoc, Category.assoc, Datum.baseChange_obj_map]

/-- Recover an actual isomorphism of the base-changed Čech data. -/
def toCrossIso : CrossIso (d.baseChange f) (e.baseChange f) where
  arrow := v.liftedArrow
  source := v.lifted_source
  target := v.lifted_target
  natural := (natural_iff _ v.lifted_source v.lifted_target _ v.lifted_map).mpr v.natural

end RelativeIso

/-- Comparison on actual isomorphisms, without a lifting or a normality hypothesis. -/
def baseChangeIsoEquiv (f : X ⟶ S) (d : Datum D a) (e : Datum D b) :
    CrossIso (d.baseChange f) (e.baseChange f) ≃ RelativeIso f d e where
  toFun := CrossIso.toRelative
  invFun := RelativeIso.toCrossIso
  left_inv r := by
    have h : r.toRelative.liftedArrow = r.arrow := by
      apply arrow_ext f D
      · exact r.toRelative.lifted_base.trans (cross_base r.arrow r.source).symm
      · rw [RelativeIso.lifted_map]
        exact Iso.hom_inv_id_assoc _ _
    change (⟨r.toRelative.liftedArrow, _, _, _⟩ : CrossIso _ _) = r
    cases r
    congr 1
  right_inv v := by
    have h : (overlapIso f a b).inv ≫ v.liftedArrow ≫ rMap f D = v.arrow := by
      rw [RelativeIso.lifted_map, Iso.inv_hom_id_assoc]
    change (⟨(overlapIso f a b).inv ≫ v.liftedArrow ≫ rMap f D, _, _, _⟩ : RelativeIso _ _ _) = v
    cases v
    congr 1

/-- Geometric pullback of an isomorphism on the two presentations. -/
def CrossIso.baseChange (r : CrossIso d e) (f : X ⟶ S) :
    CrossIso (d.baseChange f) (e.baseChange f) := (r.restrictTo f).toCrossIso

@[simp] theorem CrossIso.baseChange_toRelative (r : CrossIso d e) (f : X ⟶ S) :
    (r.baseChange f).toRelative = r.restrictTo f :=
  (baseChangeIsoEquiv f d e).apply_symm_apply (r.restrictTo f)

/-- On arrows this is exactly pullback of the original common-refinement map. -/
theorem CrossIso.baseChange_arrow (r : CrossIso d e) (f : X ⟶ S) :
    (r.baseChange f).arrow ≫ rMap f D = forget f a b ≫ r.arrow := by
  refine (r.restrictTo f).lifted_map.trans ?_
  exact hom_forget_assoc f a b r.arrow

/-- The actual generic fibre over a field, with atlas projection `pullback.fst η D.p`
and cover `pullback.fst η a`. -/
abbrev Datum.genericDescent {K : Type} [Field K] (d : Datum D a)
    (η : Spec (CommRingCat.of K) ⟶ S) : Datum (D.baseChange η) (pullback.fst η a) :=
  d.baseChange η

/-- The comparison over `Spec K` applies to arbitrary field-valued points. -/
def genericDescentIsoEquiv {K : Type} [Field K] (η : Spec (CommRingCat.of K) ⟶ S)
    (d : Datum D a) (e : Datum D b) :
    CrossIso (d.genericDescent η) (e.genericDescent η) ≃ RelativeIso η d e :=
  baseChangeIsoEquiv η d e

/-- Extension and uniqueness for isomorphisms of the two actual restrictions. -/
def integralDescentIsoEquiv [Etale a] [Etale b] [QuasiCompact f] [QuasiSeparated f]
    (hf : IntegralLLP f) (d : Datum D a) (e : Datum D b) :
    CrossIso d e ≃ CrossIso (d.baseChange f) (e.baseChange f) :=
  (genericIsoEquiv hf d e).trans (baseChangeIsoEquiv f d e).symm

@[simp] theorem integralDescentIsoEquiv_apply [Etale a] [Etale b] [QuasiCompact f]
    [QuasiSeparated f] (hf : IntegralLLP f) (r : CrossIso d e) :
    integralDescentIsoEquiv hf d e r = r.baseChange f := rfl

/-- For a normal domain the generic-point specialization needs no lifting hypothesis. -/
def fractionDescentIsoEquiv {R : Type} (K : Type) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {D : Atlas (Sp R)} {a : A ⟶ Sp R} {b : B ⟶ Sp R} [Etale a] [Etale b]
    (d : Datum D a) (e : Datum D b) :
    CrossIso d e ≃ CrossIso (d.genericDescent (Sp.map (algebraMap R K)))
      (e.genericDescent (Sp.map (algebraMap R K))) :=
  integralDescentIsoEquiv (fraction_llp R K) d e

/-! ## Reading the upstream `GenericDatum` on the new base

The integral chart in `GenericDatum` is part of its input. Its transitions need
only exist on the restricted overlap. We use the actual diagonal and all three
faces on the new base, before any extension argument.
-/

namespace BaseChange
variable (f a)

abbrev pairMap : pair (pullback.fst f a) ⟶ pullback f (base a) := (overlapIso f a a).hom

@[reassoc] theorem pairMap_base : pairMap f a ≫ pullback.fst f (base a) =
    base (pullback.fst f a) := hom_point f a a

@[reassoc] theorem pairMap_p1 : pairMap f a ≫ pullback.snd f (base a) ≫ p1 a =
    p1 (pullback.fst f a) ≫ pullback.snd f a := by
  rw [← Category.assoc]
  exact (congrArg (fun k => k ≫ p1 a) (hom_forget f a a)).trans (forget_fst f a a)

@[reassoc] theorem pairMap_p2 : pairMap f a ≫ pullback.snd f (base a) ≫ p2 a =
    p2 (pullback.fst f a) ≫ pullback.snd f a := by
  rw [← Category.assoc]
  exact (congrArg (fun k => k ≫ p2 a) (hom_forget f a a)).trans (forget_snd f a a)

theorem diag_pairMap : diag (pullback.fst f a) ≫ pairMap f a = restrictMap f (diag a) (diag_base a) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pairMap_base, diag_base, restrictMap_fst]
  · apply pullback.hom_ext
    · change _ ≫ p1 a = _ ≫ p1 a
      simp only [Category.assoc, pairMap_p1, diag_p1_assoc, restrictMap_snd_assoc, diag_p1,
        Category.comp_id]
    · change _ ≫ p2 a = _ ≫ p2 a
      simp only [Category.assoc, pairMap_p2, diag_p2_assoc, restrictMap_snd_assoc, diag_p2,
        Category.comp_id]

/-- Comparison on the triple intersection. -/
def tripleMap : triple (pullback.fst f a) ⟶ pullback f (tripleBase a) :=
  pullback.lift (tripleBase (pullback.fst f a))
    (pullback.lift (p12 (pullback.fst f a) ≫ pairMap f a ≫ pullback.snd f (base a))
      (q3 (pullback.fst f a) ≫ pullback.snd f a)
      (show _ ≫ base a = _ ≫ a by
        simp only [Category.assoc, ← pullback.condition, pairMap_base_assoc, p12_base_assoc]
        exact pullback.condition_assoc f))
    (by change _ = _ ≫ pullback.fst (base a) a ≫ base a
        rw [pullback.lift_fst_assoc]
        simp only [Category.assoc, ← pullback.condition, pairMap_base_assoc, p12_base_assoc])

@[reassoc] theorem tripleMap_base : tripleMap f a ≫ pullback.fst f (tripleBase a) =
    tripleBase (pullback.fst f a) := pullback.lift_fst ..

@[reassoc] theorem tripleMap_p12 : tripleMap f a ≫ pullback.snd f (tripleBase a) ≫ p12 a =
    p12 (pullback.fst f a) ≫ pairMap f a ≫ pullback.snd f (base a) := by
  rw [tripleMap, pullback.lift_snd_assoc]
  exact pullback.lift_fst ..

@[reassoc] theorem tripleMap_q1 : tripleMap f a ≫ pullback.snd f (tripleBase a) ≫ q1 a =
    q1 (pullback.fst f a) ≫ pullback.snd f a := by
  rw [← p12_p1 a, tripleMap_p12_assoc, pairMap_p1, p12_p1_assoc]

@[reassoc] theorem tripleMap_q2 : tripleMap f a ≫ pullback.snd f (tripleBase a) ≫ q2 a =
    q2 (pullback.fst f a) ≫ pullback.snd f a := by
  rw [← p12_p2 a, tripleMap_p12_assoc, pairMap_p2, p12_p2_assoc]

@[reassoc] theorem tripleMap_q3 : tripleMap f a ≫ pullback.snd f (tripleBase a) ≫ q3 a =
    q3 (pullback.fst f a) ≫ pullback.snd f a := by
  rw [tripleMap, pullback.lift_snd_assoc]
  exact pullback.lift_snd ..

private theorem face_map (j : triple (pullback.fst f a) ⟶ pair (pullback.fst f a))
    (i : triple a ⟶ pair a) (hi : i ≫ base a = tripleBase a)
    (hj : j ≫ base (pullback.fst f a) = tripleBase (pullback.fst f a))
    (h₁ : tripleMap f a ≫ pullback.snd f (tripleBase a) ≫ i ≫ p1 a =
      j ≫ p1 (pullback.fst f a) ≫ pullback.snd f a)
    (h₂ : tripleMap f a ≫ pullback.snd f (tripleBase a) ≫ i ≫ p2 a =
      j ≫ p2 (pullback.fst f a) ≫ pullback.snd f a) :
    j ≫ pairMap f a = tripleMap f a ≫ restrictMap f i hi := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pairMap_base, hj, restrictMap_fst, tripleMap_base]
  · apply pullback.hom_ext
    · change _ ≫ p1 a = _ ≫ p1 a
      simp only [Category.assoc, pairMap_p1, restrictMap_snd_assoc, h₁]
    · change _ ≫ p2 a = _ ≫ p2 a
      simp only [Category.assoc, pairMap_p2, restrictMap_snd_assoc, h₂]

@[reassoc] theorem p12_pairMap : p12 (pullback.fst f a) ≫ pairMap f a =
    tripleMap f a ≫ restrictMap f (p12 a) (p12_base a) := by
  apply face_map _ _ _ _ _ (p12_base _) <;>
    simp only [p12_p1, p12_p2, p12_p1_assoc, p12_p2_assoc, tripleMap_q1, tripleMap_q2]

@[reassoc] theorem p23_pairMap : p23 (pullback.fst f a) ≫ pairMap f a =
    tripleMap f a ≫ restrictMap f (p23 a) (p23_base a) := by
  apply face_map _ _ _ _ _ (p23_base _) <;>
    simp only [p23_p1, p23_p2, p23_p1_assoc, p23_p2_assoc, tripleMap_q2, tripleMap_q3]

@[reassoc] theorem p13_pairMap : p13 (pullback.fst f a) ≫ pairMap f a =
    tripleMap f a ≫ restrictMap f (p13 a) (p13_base a) := by
  apply face_map _ _ _ _ _ (p13_base _) <;>
    simp only [p13_p1, p13_p2, p13_p1_assoc, p13_p2_assoc, tripleMap_q1, tripleMap_q3]

end BaseChange
namespace GenericDatum
variable (c : GenericDatum D f a)

def fibreArrow : pair (pullback.fst f a) ⟶ (D.baseChange f).R :=
  pullback.lift (base (pullback.fst f a)) (pairMap f a ≫ c.arrow)
    (by rw [Category.assoc (pairMap f a), ← Category.assoc c.arrow, c.source,
          Category.assoc (pullback.snd f _), Category.assoc (p1 a), c.over, pairMap_p1_assoc,
          ← pullback.condition]
        exact Category.assoc _ _ _)

theorem fibreArrow_base : c.fibreArrow ≫ rBase f D = base (pullback.fst f a) := pullback.lift_fst ..

theorem fibreArrow_map : c.fibreArrow ≫ rMap f D = pairMap f a ≫ c.arrow := pullback.lift_snd ..

/-- Read the restricted transitions as a genuine datum over `X`, without
choosing an extension of those transitions over `S`. -/
def onBaseChange : Datum (D.baseChange f) (pullback.fst f a) where
  obj := restrictMap f c.obj c.over
  over := restrictMap_fst f c.obj c.over
  arrow := c.fibreArrow
  source := by
    apply obj_ext f D
    · rw [Category.assoc, s_base, fibreArrow_base, Category.assoc]
      exact (congrArg (fun k => p1 (pullback.fst f a) ≫ k) (restrictMap_fst f c.obj c.over)).symm
    · rw [Category.assoc, s_map, ← Category.assoc, fibreArrow_map, Category.assoc, c.source,
        pairMap_p1_assoc, Category.assoc, uMap, restrictMap_snd]
  target := by
    apply obj_ext f D
    · rw [Category.assoc, t_base, fibreArrow_base, Category.assoc]
      exact (p1_base _).trans
        (congrArg (fun k => p2 (pullback.fst f a) ≫ k) (restrictMap_fst f c.obj c.over)).symm
    · rw [Category.assoc, t_map, ← Category.assoc, fibreArrow_map, Category.assoc, c.target,
        pairMap_p2_assoc, Category.assoc, uMap, restrictMap_snd]
  identity := by
    apply arrow_ext f D
    · rw [Category.assoc, fibreArrow_base, diag_base, Category.assoc, unit_base]
      exact (restrictMap_fst f c.obj c.over).symm
    · rw [Category.assoc, fibreArrow_map, ← Category.assoc, diag_pairMap, c.identity,
        Category.assoc, unit_map, uMap, restrictMap_snd_assoc]
  cocycle := by
    apply arrow_ext f D
    · simp only [join_base, Category.assoc, fibreArrow_base, p12_base, p13_base]
    · obtain ⟨h, hc⟩ := c.cocycle
      have h' := congrArg (fun k => tripleMap f a ≫ k) hc
      rw [D.pre_join] at h'
      simpa only [join_map, Category.assoc, fibreArrow_map, p12_pairMap_assoc,
        p23_pairMap_assoc, p13_pairMap_assoc] using h'

/-- The direct construction agrees with restriction of any integral extension. -/
theorem onBaseChange_eq (d : Datum D a) (ho : d.obj = c.obj)
    (ha : pullback.snd f (base a) ≫ d.arrow = c.arrow) : c.onBaseChange = d.baseChange f := by
  have hobj : c.onBaseChange.obj = (d.baseChange f).obj := by
    apply obj_ext f D
    · rw [Datum.over, Datum.over]
    · exact (restrictMap_snd f c.obj c.over).trans
        (by rw [Datum.baseChange_obj_map, ho])
  have harr : c.onBaseChange.arrow = (d.baseChange f).arrow := by
    apply arrow_ext f D
    · exact c.fibreArrow_base.trans (arrow_base f d).symm
    · refine c.fibreArrow_map.trans ?_
      rw [← ha]
      exact (hom_forget_assoc f a a d.arrow).trans (arrow_map f d).symm
  cases he : c.onBaseChange
  cases hk : d.baseChange f
  rw [he, hk] at hobj harr
  congr 1

end GenericDatum
end
end Bridge434.Cech
