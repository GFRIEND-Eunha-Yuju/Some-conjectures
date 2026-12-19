import GenericDescent
import GaloisMatchCover

/-!
# Iterated base change for Čech descent

Relative isomorphisms restrict along any commuting triangle. We compare the
actual atlases and covers for `Y ⟶ X ⟶ S` with those for `Y ⟶ S` using
cartesian squares. Faithfulness of restriction needs a separate argument.
-/

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false

variable {S X Y Z A B W : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ X} {k : Z ⟶ Y}
  {D : Atlas S} {a : A ⟶ S} {b : B ⟶ S} {d : Datum D a} {e : Datum D b}

namespace BaseChange
variable {t : Y ⟶ S} {u : Z ⟶ S}

/-- Projection of a restricted chart along a triangle over `S`. -/
def project (g : Y ⟶ X) (h : g ≫ f = t) (a : A ⟶ S) : pullback t a ⟶ pullback f a :=
  pullback.lift (pullback.fst t a ≫ g) (pullback.snd t a)
    (by rw [Category.assoc, h, pullback.condition])

@[reassoc] theorem project_fst (h : g ≫ f = t) (a : A ⟶ S) :
    project g h a ≫ pullback.fst f a = pullback.fst t a ≫ g := pullback.lift_fst ..

@[reassoc] theorem project_snd (h : g ≫ f = t) (a : A ⟶ S) :
    project g h a ≫ pullback.snd f a = pullback.snd t a := pullback.lift_snd ..

@[reassoc] theorem lift_project (h : g ≫ f = t) (w : W ⟶ Y) (i : W ⟶ A)
    (hi : w ≫ t = i ≫ a) :
    pullback.lift w i hi ≫ project g h a =
      pullback.lift (w ≫ g) i (by rw [Category.assoc, h, hi]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, project_fst, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, project_snd, pullback.lift_snd, pullback.lift_snd]

@[simp] theorem project_id (f : X ⟶ S) (a : A ⟶ S) :
    project (𝟙 X) (Category.id_comp f) a = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [project_fst, Category.comp_id, Category.id_comp]
  · rw [project_snd, Category.id_comp]

@[reassoc] theorem project_comp (h : g ≫ f = t) (l : k ≫ t = u) (a : A ⟶ S) :
    project k l a ≫ project g h a =
      project (k ≫ g) (show (k ≫ g) ≫ f = u by rw [Category.assoc, h, l]) a := by
  apply pullback.hom_ext
  · rw [Category.assoc, project_fst, project_fst_assoc, project_fst]
  · rw [Category.assoc, project_snd, project_snd, project_snd]

theorem project_isPullback (h : g ≫ f = t) (a : A ⟶ S) :
    IsPullback (pullback.fst t a) (project g h a) g (pullback.fst f a) := by
  refine IsPullback.of_bot ?_ (project_fst h a).symm (IsPullback.of_hasPullback f a)
  rw [project_snd, h]
  exact IsPullback.of_hasPullback t a

/-- In particular this projection is epi for faithfully flat base change. -/
theorem project_epi [Flat g] [Surjective g] (h : g ≫ f = t) (a : A ⟶ S) :
    Epi (project g h a) := by
  have : Flat (project g h a) :=
    MorphismProperty.of_isPullback (P := @Flat) (project_isPullback h a) inferInstance
  have : Surjective (project g h a) :=
    MorphismProperty.of_isPullback (P := @Surjective) (project_isPullback h a) inferInstance
  exact Flat.epi_of_flat_of_surjective _

end BaseChange
open BaseChange

namespace RelativeIso
variable {t : Y ⟶ S} {u : Z ⟶ S}

theorem eq_of_arrow_eq {v w : RelativeIso f d e} (h : v.arrow = w.arrow) : v = w := by
  cases v
  cases w
  congr 1

/-- The flexible target `t` keeps the unit and associativity laws free of casts. -/
def restrictAlong (v : RelativeIso f d e) (g : Y ⟶ X) (h : g ≫ f = t) : RelativeIso t d e where
  arrow := project g h (pullback.fst a b ≫ a) ≫ v.arrow
  source := by rw [Category.assoc, v.source, project_snd_assoc]
  target := by rw [Category.assoc, v.target, project_snd_assoc]
  natural w i j hi hj := by
    simpa only [RelativeSquare, lift_project_assoc] using
      v.natural (w ≫ g) i j (by rw [Category.assoc, h, hi]) (by rw [Category.assoc, h, hj])

abbrev restrictTo (v : RelativeIso f d e) (g : Y ⟶ X) : RelativeIso (g ≫ f) d e :=
  v.restrictAlong g rfl

@[simp] theorem restrictAlong_id (v : RelativeIso f d e) :
    v.restrictAlong (𝟙 X) (Category.id_comp f) = v := by
  apply eq_of_arrow_eq
  simp only [restrictAlong, project_id, Category.id_comp]

theorem restrictAlong_comp (v : RelativeIso f d e) (h : g ≫ f = t) (l : k ≫ t = u) :
    (v.restrictAlong g h).restrictAlong k l =
      v.restrictAlong (k ≫ g) (by rw [Category.assoc, h, l]) := by
  apply eq_of_arrow_eq
  exact project_comp_assoc h l _ _

theorem restrictAlong_injective [Flat g] [Surjective g] (h : g ≫ f = t) :
    Function.Injective (fun v : RelativeIso f d e => v.restrictAlong g h) := by
  intro v w hv
  have := project_epi h (pullback.fst a b ≫ a)
  apply eq_of_arrow_eq
  exact (cancel_epi (project g h (pullback.fst a b ≫ a))).mp (congrArg RelativeIso.arrow hv)

theorem restrictTo_eq_iff (g : Y ⟶ X) [Flat g] [Surjective g] (v w : RelativeIso f d e) :
    v.restrictTo g = w.restrictTo g ↔ v = w :=
  (restrictAlong_injective (g := g) (f := f) (d := d) (e := e) rfl).eq_iff

end RelativeIso

namespace CrossIso

theorem restrictAlong_comp (r : CrossIso d e) {t : Y ⟶ S} (h : g ≫ f = t) :
    (r.restrictTo f).restrictAlong g h = r.restrictTo t := by
  apply RelativeIso.eq_of_arrow_eq
  exact project_snd_assoc h _ _

/-- Strict compatibility on the original atlas, for arbitrary base maps. -/
@[simp] theorem restrictTo_comp (r : CrossIso d e) (f : X ⟶ S) (g : Y ⟶ X) :
    (r.restrictTo f).restrictTo g = r.restrictTo (g ≫ f) := r.restrictAlong_comp rfl

theorem restrictTo_injective (f : X ⟶ S) [Flat f] [Surjective f] :
    Function.Injective (CrossIso.restrictTo (d := d) (e := e) f) := by
  rintro ⟨r,_,_,_⟩ ⟨s,_,_,_⟩ h
  have := Flat.epi_of_flat_of_surjective (pullback.snd f (pullback.fst a b ≫ a))
  have he : r = s := (cancel_epi _).mp (congrArg RelativeIso.arrow h)
  cases he
  rfl

/-- After a generic restriction and a faithfully flat extension, equality still
reflects equality of the original isomorphisms. -/
theorem restrictTo_comp_eq_iff [Etale a] [Etale b] [QuasiCompact f] [QuasiSeparated f]
    (hf : IntegralLLP f) (g : Y ⟶ X) [Flat g] [Surjective g] (r s : CrossIso d e) :
    r.restrictTo (g ≫ f) = s.restrictTo (g ≫ f) ↔ r = s := by
  rw [← restrictTo_comp, ← restrictTo_comp, RelativeIso.restrictTo_eq_iff]
  exact (restrictTo_bijective hf d e).1.eq_iff

end CrossIso

/-! ## The canonical comparison of the two pulled-back atlases -/

namespace BaseChange
variable (f g D)

/-- The cover isomorphism is the one supplied by pasting the two cartesian squares. -/
def compIso (a : A ⟶ S) : pullback g (pullback.fst f a) ≅ pullback (g ≫ f) a :=
  ((IsPullback.of_hasPullback g (pullback.fst f a)).paste_vert
    (IsPullback.of_hasPullback f a)).isoPullback

@[reassoc] theorem compIso_fst (a : A ⟶ S) :
    (compIso f g a).hom ≫ pullback.fst (g ≫ f) a = pullback.fst g (pullback.fst f a) :=
  IsPullback.isoPullback_hom_fst _

@[reassoc] theorem compIso_snd (a : A ⟶ S) :
    (compIso f g a).hom ≫ pullback.snd (g ≫ f) a =
      pullback.snd g (pullback.fst f a) ≫ pullback.snd f a :=
  IsPullback.isoPullback_hom_snd _

/-- On objects the atlas comparison is precisely the cover comparison for `D.p`. -/
def compUIso : ((D.baseChange f).baseChange g).U ≅ (D.baseChange (g ≫ f)).U :=
  compIso f g D.p

@[reassoc] theorem compU_base : (compUIso f g D).hom ≫ (D.baseChange (g ≫ f)).p =
    ((D.baseChange f).baseChange g).p := compIso_fst f g D.p

@[reassoc] theorem compU_map : (compUIso f g D).hom ≫ uMap (g ≫ f) D =
    uMap g (D.baseChange f) ≫ uMap f D := compIso_snd f g D.p

/-- The arrow scheme uses the actual source map on the intermediate atlas. -/
theorem compR_isPullback : IsPullback (rBase g (D.baseChange f))
    (rMap g (D.baseChange f) ≫ rMap f D) (g ≫ f) (D.s ≫ D.p) := by
  have h : IsPullback (rBase g (D.baseChange f)) (rMap g (D.baseChange f)) g (rBase f D) := by
    rw [← s_base f D]
    exact IsPullback.of_hasPullback g _
  exact h.paste_vert (IsPullback.of_hasPullback f (D.s ≫ D.p))

def compRIso : ((D.baseChange f).baseChange g).R ≅ (D.baseChange (g ≫ f)).R :=
  (compR_isPullback f g D).isoPullback

@[reassoc] theorem compR_base : (compRIso f g D).hom ≫ rBase (g ≫ f) D =
    rBase g (D.baseChange f) := (compR_isPullback f g D).isoPullback_hom_fst

@[reassoc] theorem compR_map : (compRIso f g D).hom ≫ rMap (g ≫ f) D =
    rMap g (D.baseChange f) ≫ rMap f D := (compR_isPullback f g D).isoPullback_hom_snd

@[reassoc] theorem compR_source : (compRIso f g D).hom ≫ (D.baseChange (g ≫ f)).s =
    ((D.baseChange f).baseChange g).s ≫ (compUIso f g D).hom := by
  apply obj_ext (g ≫ f) D
  · simp only [Category.assoc, s_base, compR_base, compU_base]
  · simp only [Category.assoc, s_map, compR_map_assoc, compU_map, s_map_assoc]

@[reassoc] theorem compR_target : (compRIso f g D).hom ≫ (D.baseChange (g ≫ f)).t =
    ((D.baseChange f).baseChange g).t ≫ (compUIso f g D).hom := by
  apply obj_ext (g ≫ f) D
  · simp only [Category.assoc, t_base, compR_base, compU_base]
  · simp only [Category.assoc, t_map, compR_map_assoc, compU_map, t_map_assoc]

@[reassoc] theorem compR_unit : ((D.baseChange f).baseChange g).unit ≫ (compRIso f g D).hom =
    (compUIso f g D).hom ≫ (D.baseChange (g ≫ f)).unit := by
  apply arrow_ext (g ≫ f) D
  · simp only [Category.assoc, compR_base, unit_base, compU_base]
  · simp only [Category.assoc, compR_map, unit_map, unit_map_assoc, compU_map_assoc]

@[reassoc] theorem compR_inv : ((D.baseChange f).baseChange g).inv ≫ (compRIso f g D).hom =
    (compRIso f g D).hom ≫ (D.baseChange (g ≫ f)).inv := by
  apply arrow_ext (g ≫ f) D
  · simp only [Category.assoc, compR_base, inv_base]
  · simp only [Category.assoc, compR_map, inv_map, inv_map_assoc, compR_map_assoc]

/-- The two isomorphisms respect multiplication on every scheme of test points. -/
theorem compR_join (i j : W ⟶ ((D.baseChange f).baseChange g).R)
    (h : i ≫ ((D.baseChange f).baseChange g).t = j ≫ ((D.baseChange f).baseChange g).s) :
    ((D.baseChange f).baseChange g).join i j h ≫ (compRIso f g D).hom =
      (D.baseChange (g ≫ f)).join (i ≫ (compRIso f g D).hom) (j ≫ (compRIso f g D).hom)
        (by rw [Category.assoc, Category.assoc, compR_target, compR_source,
              ← Category.assoc, h, Category.assoc]) := by
  apply arrow_ext (g ≫ f) D
  · simp only [Category.assoc, compR_base, join_base]
  · rw [Category.assoc, compR_map, ← Category.assoc, join_map, join_map, join_map]
    simp only [Category.assoc, compR_map]

end BaseChange

/-! ## Transport of a datum along the comparison and the object isomorphism -/

namespace Datum
variable {C : Scheme.{0}} {c : C ⟶ Y}

/-- Change the atlas of an arbitrary datum over the iterated atlas. The cover
and its complete Čech nerve are unchanged. -/
def toComposite (v : Datum ((D.baseChange f).baseChange g) c) :
    Datum (D.baseChange (g ≫ f)) c where
  obj := v.obj ≫ (compUIso f g D).hom
  over := by rw [Category.assoc, compU_base, v.over]
  arrow := v.arrow ≫ (compRIso f g D).hom
  source := by rw [Category.assoc, compR_source, ← Category.assoc, v.source, Category.assoc]
  target := by rw [Category.assoc, compR_target, ← Category.assoc, v.target, Category.assoc]
  identity := by rw [← Category.assoc, v.identity, Category.assoc, compR_unit, Category.assoc]
  cocycle := by
    simpa only [compR_join, Category.assoc] using
      congrArg (fun l => l ≫ (compRIso f g D).hom) v.cocycle

theorem toComposite_transport (v : Datum ((D.baseChange f).baseChange g) c)
    (i j : W ⟶ C) (h : i ≫ c = j ≫ c) :
    v.toComposite.transport i j h = v.transport i j h ≫ (compRIso f g D).hom :=
  (Category.assoc _ _ _).symm

variable (d) (f : X ⟶ S) (g : Y ⟶ X)

/-- The objects agree along the canonical cover isomorphism. -/
@[reassoc] theorem baseChange_comp_obj :
    ((d.baseChange f).baseChange g).toComposite.obj =
      (compIso f g a).hom ≫ (d.baseChange (g ≫ f)).obj := by
  apply obj_ext (g ≫ f) D
  · rw [over, Category.assoc, over, compIso_fst]
  · change (_ ≫ (compUIso f g D).hom) ≫ _ = _
    simp only [Category.assoc, compU_map, baseChange_obj_map, baseChange_obj_map_assoc,
      compIso_snd_assoc]

/-- Every transition agrees on the two presentations, before descent. -/
theorem baseChange_comp_transport (i j : W ⟶ pullback g (pullback.fst f a))
    (h : i ≫ pullback.fst g (pullback.fst f a) = j ≫ pullback.fst g (pullback.fst f a)) :
    ((d.baseChange f).baseChange g).toComposite.transport i j h =
      (d.baseChange (g ≫ f)).transport (i ≫ (compIso f g a).hom) (j ≫ (compIso f g a).hom)
        (by rw [Category.assoc, Category.assoc, compIso_fst, h]) := by
  apply arrow_ext (g ≫ f) D
  · rw [← s_base, Datum.transport_s_assoc, Datum.transport_s_assoc, Category.assoc,
      over, over, compIso_fst]
  · rw [toComposite_transport, Category.assoc, compR_map, ← Category.assoc,
      baseChange_transport, baseChange_transport, baseChange_transport]
    simp only [Category.assoc, compIso_snd]

/-- The canonical isomorphism from the iterated pullback (transported along
`compUIso` and `compRIso`) to the pullback along the composite. Its arrow on
the mixed refinement is the transition between the two corresponding lifts. -/
def baseChangeCompIso : CrossIso ((d.baseChange f).baseChange g).toComposite
    (d.baseChange (g ≫ f)) where
  arrow := (d.baseChange (g ≫ f)).transport
    (pullback.fst (pullback.fst g (pullback.fst f a)) (pullback.fst (g ≫ f) a) ≫
      (compIso f g a).hom) (pullback.snd _ _)
    (by rw [Category.assoc, compIso_fst, pullback.condition])
  source := by rw [Datum.transport_s, Category.assoc, baseChange_comp_obj]
  target := by rw [Datum.transport_t]
  natural i j h := by
    simp only [CrossSquare, CrossLeft, CrossRight, baseChange_comp_transport,
      Datum.pre_transport, Category.assoc, Datum.transport_comp]

end Datum

/-! ## Comparison on all isomorphisms, including those defined only over `Y` -/

namespace BaseChange
variable (f g a b)

/-- Both common refinements are pullbacks of the same two charts over `Y`. -/
theorem compOverlap_isPullback :
    IsPullback (left g (pullback.fst f a) (pullback.fst f b) ≫ (compIso f g a).hom)
      (right g (pullback.fst f a) (pullback.fst f b) ≫ (compIso f g b).hom)
      (pullback.fst (g ≫ f) a) (pullback.fst (g ≫ f) b) := by
  refine (IsPullback.of_hasPullback (pullback.fst g (pullback.fst f a))
    (pullback.fst g (pullback.fst f b))).of_iso (Iso.refl _) (compIso f g a) (compIso f g b)
    (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp only [Iso.refl_hom, Category.id_comp, Category.comp_id,
      compIso_fst, left, right]

def compOverlapIso : overlap g (pullback.fst f a) (pullback.fst f b) ≅ overlap (g ≫ f) a b :=
  (compOverlap_isPullback f g a b).isoPullback

@[reassoc] theorem compOverlap_left :
    (compOverlapIso f g a b).hom ≫ left (g ≫ f) a b =
      left g (pullback.fst f a) (pullback.fst f b) ≫ (compIso f g a).hom :=
  (compOverlap_isPullback f g a b).isoPullback_hom_fst

@[reassoc] theorem compOverlap_right :
    (compOverlapIso f g a b).hom ≫ right (g ≫ f) a b =
      right g (pullback.fst f a) (pullback.fst f b) ≫ (compIso f g b).hom :=
  (compOverlap_isPullback f g a b).isoPullback_hom_snd

@[reassoc] theorem compOverlap_point :
    (compOverlapIso f g a b).hom ≫ point (g ≫ f) a b =
      point g (pullback.fst f a) (pullback.fst f b) := by
  rw [point, compOverlap_left_assoc, compIso_fst]

@[reassoc] theorem compOverlap_forget :
    (compOverlapIso f g a b).hom ≫ forget (g ≫ f) a b =
      forget g (pullback.fst f a) (pullback.fst f b) ≫ forget f a b := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, forget_fst, forget_fst, compOverlap_left_assoc,
      compIso_snd, left, forget_fst_assoc]
  · rw [Category.assoc, Category.assoc, forget_snd, forget_snd, compOverlap_right_assoc,
      compIso_snd, right, forget_snd_assoc]

/-- Going through the original overlap intertwines the two descriptions of
restriction, even for an arrow which has no extension to `S`. -/
@[reassoc] theorem compOverlap_project :
    (compOverlapIso f g a b).hom ≫ (overlapIso (g ≫ f) a b).hom ≫
        project g (show g ≫ f = g ≫ f from rfl) (pullback.fst a b ≫ a) =
      forget g (pullback.fst f a) (pullback.fst f b) ≫ (overlapIso f a b).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, project_fst, hom_point, hom_point_assoc, compOverlap_point_assoc]
    exact (overlap_isPullback g (pullback.fst f a) (pullback.fst f b)).w
  · simp only [Category.assoc, project_snd, hom_forget, compOverlap_forget]

section Comparison
variable {f g a b}
  (r : overlap g (pullback.fst f a) (pullback.fst f b) ⟶ ((D.baseChange f).baseChange g).R)
  (v : overlap (g ≫ f) a b ⟶ (D.baseChange (g ≫ f)).R)
  (hv : r ≫ (compRIso f g D).hom = (compOverlapIso f g a b).hom ≫ v)

include hv in
theorem comp_source_iff (d : Datum D a) :
    r ≫ ((D.baseChange f).baseChange g).s =
      left g (pullback.fst f a) (pullback.fst f b) ≫ ((d.baseChange f).baseChange g).obj ↔
    v ≫ (D.baseChange (g ≫ f)).s = left (g ≫ f) a b ≫ (d.baseChange (g ≫ f)).obj := by
  rw [← cancel_mono (compUIso f g D).hom, ← cancel_epi (compOverlapIso f g a b).hom]
  have h := d.baseChange_comp_obj f g
  change ((d.baseChange f).baseChange g).obj ≫ (compUIso f g D).hom = _ at h
  rw [Category.assoc, ← compR_source, ← Category.assoc, hv, Category.assoc, Category.assoc, h,
    compOverlap_left_assoc]

include hv in
theorem comp_target_iff (e : Datum D b) :
    r ≫ ((D.baseChange f).baseChange g).t =
      right g (pullback.fst f a) (pullback.fst f b) ≫ ((e.baseChange f).baseChange g).obj ↔
    v ≫ (D.baseChange (g ≫ f)).t = right (g ≫ f) a b ≫ (e.baseChange (g ≫ f)).obj := by
  rw [← cancel_mono (compUIso f g D).hom, ← cancel_epi (compOverlapIso f g a b).hom]
  have h := e.baseChange_comp_obj f g
  change ((e.baseChange f).baseChange g).obj ≫ (compUIso f g D).hom = _ at h
  rw [Category.assoc, ← compR_target, ← Category.assoc, hv, Category.assoc, Category.assoc, h,
    compOverlap_right_assoc]

include hv in
/-- Equivalence of the two naturality conditions after the canonical change of atlas. -/
theorem comp_natural_iff
    (hs : r ≫ ((D.baseChange f).baseChange g).s =
      left g (pullback.fst f a) (pullback.fst f b) ≫ ((d.baseChange f).baseChange g).obj)
    (ht : r ≫ ((D.baseChange f).baseChange g).t =
      right g (pullback.fst f a) (pullback.fst f b) ≫ ((e.baseChange f).baseChange g).obj)
    (vs : v ≫ (D.baseChange (g ≫ f)).s = left (g ≫ f) a b ≫ (d.baseChange (g ≫ f)).obj)
    (vt : v ≫ (D.baseChange (g ≫ f)).t = right (g ≫ f) a b ≫ (e.baseChange (g ≫ f)).obj) :
    (∀ {T : Scheme.{0}} (i j : T ⟶ overlap g (pullback.fst f a) (pullback.fst f b))
      (h : i ≫ point g (pullback.fst f a) (pullback.fst f b) =
        j ≫ point g (pullback.fst f a) (pullback.fst f b)),
      CrossSquare ((d.baseChange f).baseChange g) ((e.baseChange f).baseChange g) r hs ht i j h) ↔
    (∀ {T : Scheme.{0}} (i j : T ⟶ overlap (g ≫ f) a b)
      (h : i ≫ point (g ≫ f) a b = j ≫ point (g ≫ f) a b),
      CrossSquare (d.baseChange (g ≫ f)) (e.baseChange (g ≫ f)) v vs vt i j h) := by
  have sq {T : Scheme.{0}} (i j : T ⟶ overlap g (pullback.fst f a) (pullback.fst f b))
      (h : i ≫ point g (pullback.fst f a) (pullback.fst f b) =
        j ≫ point g (pullback.fst f a) (pullback.fst f b)) :
      CrossSquare ((d.baseChange f).baseChange g) ((e.baseChange f).baseChange g) r hs ht i j h ↔
        CrossSquare (d.baseChange (g ≫ f)) (e.baseChange (g ≫ f)) v vs vt
          (i ≫ (compOverlapIso f g a b).hom) (j ≫ (compOverlapIso f g a b).hom)
          (by change (_ ≫ _) ≫ point _ _ _ = (_ ≫ _) ≫ point _ _ _
              rw [Category.assoc, Category.assoc, compOverlap_point, h]) := by
    rw [CrossSquare, ← cancel_mono (compRIso f g D).hom]
    simp only [CrossSquare, CrossLeft, CrossRight, compR_join, ← Datum.toComposite_transport,
      Datum.baseChange_comp_transport, Category.assoc, hv, compOverlap_left,
      compOverlap_right, left, right]
  constructor
  · intro hn T i j h
    let c := compOverlapIso f g a b
    have hi : c.inv ≫ point g (pullback.fst f a) (pullback.fst f b) = point (g ≫ f) a b :=
      c.inv_comp_eq.mpr (compOverlap_point f g a b).symm
    have h' := sq (i ≫ c.inv) (j ≫ c.inv) (by rw [Category.assoc, Category.assoc, hi, h])
    simpa only [Category.assoc, c, Iso.inv_hom_id, Category.comp_id] using h'.mp (hn _ _ _)
  · intro hn T i j h
    exact (sq i j h).mpr (hn _ _ _)

end Comparison
end BaseChange

theorem CrossIso.eq_of_arrow_eq {r s : CrossIso d e} (h : r.arrow = s.arrow) : r = s := by
  cases r
  cases s
  congr 1

/-- All isomorphisms between the iterated pullbacks correspond to isomorphisms
between the direct pullbacks. Both directions are explicit conjugations by
the overlap and arrow scheme isomorphisms. -/
def baseChangeCompIsoEquiv (f : X ⟶ S) (g : Y ⟶ X) (d : Datum D a) (e : Datum D b) :
    CrossIso ((d.baseChange f).baseChange g) ((e.baseChange f).baseChange g) ≃
    CrossIso (d.baseChange (g ≫ f)) (e.baseChange (g ≫ f)) where
  toFun r := by
    let v := (compOverlapIso f g a b).inv ≫ r.arrow ≫ (compRIso f g D).hom
    have hv : r.arrow ≫ (compRIso f g D).hom = (compOverlapIso f g a b).hom ≫ v :=
      (Iso.hom_inv_id_assoc ..).symm
    have vs := (comp_source_iff _ _ hv d).mp r.source
    have vt := (comp_target_iff _ _ hv e).mp r.target
    exact ⟨v, vs, vt, (comp_natural_iff _ _ hv r.source r.target vs vt).mp r.natural⟩
  invFun v := by
    let r := (compOverlapIso f g a b).hom ≫ v.arrow ≫ (compRIso f g D).inv
    have hv : r ≫ (compRIso f g D).hom = (compOverlapIso f g a b).hom ≫ v.arrow := by
      simp only [r, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hs := (comp_source_iff _ _ hv d).mpr v.source
    have ht := (comp_target_iff _ _ hv e).mpr v.target
    exact ⟨r, hs, ht, (comp_natural_iff _ _ hv hs ht v.source v.target).mpr v.natural⟩
  left_inv r := by
    apply CrossIso.eq_of_arrow_eq
    dsimp only
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv v := by
    apply CrossIso.eq_of_arrow_eq
    dsimp only
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem baseChangeCompIsoEquiv_arrow
    (r : CrossIso ((d.baseChange f).baseChange g) ((e.baseChange f).baseChange g)) :
    (compOverlapIso f g a b).hom ≫ (baseChangeCompIsoEquiv f g d e r).arrow =
      r.arrow ≫ (compRIso f g D).hom := Iso.hom_inv_id_assoc ..

/-- Naturality with respect to restriction from `X`. The isomorphism `v` need
only exist over `X`, for example over the generic point of `S`. -/
theorem baseChangeCompIsoEquiv_restrict (v : CrossIso (d.baseChange f) (e.baseChange f))
    (g : Y ⟶ X) : baseChangeCompIsoEquiv f g d e (v.baseChange g) =
      (v.toRelative.restrictTo g).toCrossIso := by
  apply CrossIso.eq_of_arrow_eq
  apply (cancel_epi (compOverlapIso f g a b).hom).mp
  rw [baseChangeCompIsoEquiv_arrow]
  apply arrow_ext (g ≫ f) D
  · rw [Category.assoc, compR_base, cross_base _ (v.baseChange g).source, Category.assoc,
        cross_base _ (v.toRelative.restrictTo g).toCrossIso.source, compOverlap_point]
  · rw [Category.assoc, compR_map, ← Category.assoc, CrossIso.baseChange_arrow,
      Category.assoc, Category.assoc]
    simp only [RelativeIso.toCrossIso, RelativeIso.lifted_map]
    change _ = (compOverlapIso f g a b).hom ≫ (overlapIso (g ≫ f) a b).hom ≫
      project g (show g ≫ f = g ≫ f from rfl) (pullback.fst a b ≫ a) ≫ v.toRelative.arrow
    rw [compOverlap_project_assoc]
    simp only [CrossIso.toRelative, Iso.hom_inv_id_assoc]

/-- Pulling an actual isomorphism back twice agrees with direct pullback. -/
@[simp] theorem baseChangeCompIsoEquiv_apply (f : X ⟶ S) (g : Y ⟶ X) (r : CrossIso d e) :
    baseChangeCompIsoEquiv f g d e ((r.baseChange f).baseChange g) = r.baseChange (g ≫ f) := by
  rw [baseChangeCompIsoEquiv_restrict, CrossIso.baseChange_toRelative, CrossIso.restrictTo_comp]
  rfl

theorem CrossIso.baseChange_comp_arrow (r : CrossIso d e) (f : X ⟶ S) (g : Y ⟶ X) :
    ((r.baseChange f).baseChange g).arrow ≫ (compRIso f g D).hom =
      (compOverlapIso f g a b).hom ≫ (r.baseChange (g ≫ f)).arrow := by
  rw [← baseChangeCompIsoEquiv_arrow, baseChangeCompIsoEquiv_apply]

namespace BaseChange
variable (i : W ⟶ overlap g (pullback.fst f a) (pullback.fst f b)) (j : W ⟶ overlap (g ≫ f) a b)
  (h : i ≫ point g (pullback.fst f a) (pullback.fst f b) = j ≫ point (g ≫ f) a b)

/-- Two lifts to the left chart, one via each presentation. -/
def mixedLeft : W ⟶ pullback (pullback.fst g (pullback.fst f a)) (pullback.fst (g ≫ f) a) :=
  pullback.lift (i ≫ left g (pullback.fst f a) (pullback.fst f b)) (j ≫ left (g ≫ f) a b)
    (by rw [Category.assoc, Category.assoc]; exact h)

/-- The corresponding lifts to the right chart. -/
def mixedRight : W ⟶ pullback (pullback.fst g (pullback.fst f b)) (pullback.fst (g ≫ f) b) :=
  pullback.lift (i ≫ right g (pullback.fst f a) (pullback.fst f b)) (j ≫ right (g ≫ f) a b)
    (by simp only [Category.assoc, right, ← pullback.condition]; exact h)

end BaseChange

/-- The two object comparisons form a commuting square on every mixed
refinement. This also applies to isomorphisms that arise only after base change. -/
theorem baseChangeCompIso_natural
    (r : CrossIso ((d.baseChange f).baseChange g) ((e.baseChange f).baseChange g))
    (i : W ⟶ overlap g (pullback.fst f a) (pullback.fst f b)) (j : W ⟶ overlap (g ≫ f) a b)
    (h : i ≫ point g (pullback.fst f a) (pullback.fst f b) = j ≫ point (g ≫ f) a b) :
    (D.baseChange (g ≫ f)).join (mixedLeft i j h ≫ (d.baseChangeCompIso f g).arrow)
      (j ≫ (baseChangeCompIsoEquiv f g d e r).arrow)
      (by rw [Category.assoc, CrossIso.target, mixedLeft, pullback.lift_snd_assoc,
            Category.assoc, Category.assoc, CrossIso.source]) =
    (D.baseChange (g ≫ f)).join (i ≫ r.arrow ≫ (compRIso f g D).hom)
      (mixedRight i j h ≫ (e.baseChangeCompIso f g).arrow)
      (by rw [← baseChangeCompIsoEquiv_arrow, Category.assoc, Category.assoc, CrossIso.target,
            Category.assoc, CrossIso.source, mixedRight, pullback.lift_fst_assoc,
            Datum.baseChange_comp_obj, Category.assoc, compOverlap_right_assoc]) := by
  have hh : (i ≫ (compOverlapIso f g a b).hom) ≫ point (g ≫ f) a b = j ≫ point (g ≫ f) a b := by
    rw [Category.assoc, compOverlap_point, h]
  simpa only [CrossSquare, CrossLeft, CrossRight, Datum.baseChangeCompIso, mixedLeft, mixedRight,
    Datum.pre_transport, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
    compOverlap_left, compOverlap_right, baseChangeCompIsoEquiv_arrow, left, right] using
    (baseChangeCompIsoEquiv f g d e r).natural _ _ hh

/-! ## Testing equality after extension of the generic field -/

namespace CrossIso

theorem baseChange_eq_iff_restrictTo (f : X ⟶ S) (r s : CrossIso d e) :
    r.baseChange f = s.baseChange f ↔ r.restrictTo f = s.restrictTo f :=
  (baseChangeIsoEquiv f d e).symm.injective.eq_iff

theorem baseChange_eq_iff (f : X ⟶ S) [Flat f] [Surjective f] (r s : CrossIso d e) :
    r.baseChange f = s.baseChange f ↔ r = s :=
  (baseChange_eq_iff_restrictTo f r s).trans (restrictTo_injective f).eq_iff

/-- The first map is arbitrary. Faithful flatness of the second map suffices
to test whether the first restrictions were equal. -/
theorem baseChange_comp_eq_iff (f : X ⟶ S) (g : Y ⟶ X) [Flat g] [Surjective g]
    (r s : CrossIso d e) :
    r.baseChange (g ≫ f) = s.baseChange (g ≫ f) ↔ r.baseChange f = s.baseChange f := by
  rw [← baseChangeCompIsoEquiv_apply, ← baseChangeCompIsoEquiv_apply,
    (baseChangeCompIsoEquiv f g d e).injective.eq_iff, baseChange_eq_iff]

/-- For a normal domain, equality of integral isomorphisms can be checked on
one field extension of the fraction field, of arbitrary degree. -/
theorem fraction_baseChange_eq_iff {R K L : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
    {D : Atlas (Sp R)} {a : A ⟶ Sp R} {b : B ⟶ Sp R} [Etale a] [Etale b]
    {d : Datum D a} {e : Datum D b} (i : K →+* L) (r s : CrossIso d e) :
    r.baseChange (Sp.map (i.comp (algebraMap R K))) =
      s.baseChange (Sp.map (i.comp (algebraMap R K))) ↔ r = s := by
  obtain ⟨_, hs, hf⟩ := field_fpqc i
  have : Surjective (Sp.map i) := hs
  have : Flat (Sp.map i) := hf
  rw [Sp.map_comp, baseChange_comp_eq_iff]
  exact (fractionDescentIsoEquiv K d e).injective.eq_iff

end CrossIso

end
end Bridge434.Cech
