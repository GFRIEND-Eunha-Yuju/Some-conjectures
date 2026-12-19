import Eligible
import NaturalBaseChange

/-!
# The groupoid of étale descent presentations

A morphism is an actual `CrossIso` on the overlap of the two covers. For
composition we use the unique gluing in `CrossIso.compose_local`. The witness
`CrossIso.trans` used to prove transitivity of the class relation chooses from
`Nonempty` alone, so here we retain the local equation in the choice predicate.

Base change is a functor. On isomorphism classes it gives `Descent.restrict`,
and its categorical essential image corresponds to `Descent.eligible`.
-/

open AlgebraicGeometry CategoryTheory Limits
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2500
set_option backward.isDefEq.respectTransparency false

namespace Bridge434.Cech.CrossIso

variable {S A B C E W : Scheme.{0}} {D : Atlas S}
  {a : A ⟶ S} {b : B ⟶ S} {c : C ⟶ S} {p : E ⟶ S}
  {d : Datum D a} {e : Datum D b} {f : Datum D c} {g : Datum D p}

/-- Evaluate on all test schemes, including the overlap itself. -/
theorem eval_ext {r s : CrossIso d e} (h : ∀ {V : Scheme.{0}} (x : V ⟶ A) (y : V ⟶ B)
    (u : x ≫ a = y ≫ b), r.eval x y u = s.eval x y u) : r = s := by
  apply eq_of_arrow_eq
  have l : pullback.lift (pullback.fst a b) (pullback.snd a b) pullback.condition =
      𝟙 (pullback a b) := by apply pullback.hom_ext <;> simp
  simpa only [eval, l, Category.id_comp] using h (pullback.fst a b) (pullback.snd a b) pullback.condition

/-- An extra lift to any étale surjection may be required when testing equality. -/
theorem eval_ext_of_lift (b : B ⟶ S) [Etale b] [Surjective b] {r s : CrossIso d f}
    (h : ∀ {V : Scheme.{0}} (x : V ⟶ A) (y : V ⟶ B) (z : V ⟶ C)
      (u : x ≫ a = y ≫ b) (v : y ≫ b = z ≫ c),
      r.eval x z (u.trans v) = s.eval x z (u.trans v)) : r = s := by
  apply eval_ext
  intro V x z l
  let q := pullback.fst (x ≫ a) b
  let y := pullback.snd (x ≫ a) b
  have u : q ≫ x ≫ a = y ≫ b := pullback.condition
  apply (cancel_epi q).mp
  rw [pre_eval, pre_eval]
  exact h _ y _ (by rw [Category.assoc, u]) (by rw [← u, Category.assoc]; exact congrArg (q ≫ ·) l)

@[simp] theorem eval_refl (d : Datum D a) (x x' : W ⟶ A) (u : x ≫ a = x' ≫ a) :
    (refl d).eval x x' u = d.transport x x' u := rfl

variable [GroupoidLaws D]

@[simp] theorem eval_symm (r : CrossIso d e) (y : W ⟶ B) (x : W ⟶ A) (h : y ≫ b = x ≫ a) :
    r.symm.eval y x h = r.eval x y h.symm ≫ D.inv := by
  change pullback.lift y x h ≫ r.eval _ _ _ ≫ D.inv = _
  simp only [← Category.assoc, pre_eval, pullback.lift_snd, pullback.lift_fst]

section Composition
variable [Etale b] [Surjective b]

/-- The two given arrows prescribe a unique compatible arrow on the outer overlap. -/
theorem existsUnique_comp (r : CrossIso d e) (s : CrossIso e f) :
    ∃! t : CrossIso d f, ∀ {V : Scheme.{0}} (x : V ⟶ A) (y : V ⟶ B) (z : V ⟶ C)
      (u : x ≫ a = y ≫ b) (v : y ≫ b = z ≫ c),
      t.eval x z (u.trans v) = r.via s x y z u v := by
  let x := pullback.fst a c
  let z := pullback.snd a c
  let q := pullback.fst (x ≫ a) b
  let y := pullback.snd (x ≫ a) b
  have u : q ≫ x ≫ a = y ≫ b := pullback.condition
  obtain ⟨t, ht⟩ := (r.compose_local s x z pullback.condition).exists
  have hs : t ≫ D.s = x ≫ d.obj := by
    apply (cancel_epi q).mp
    rw [← Category.assoc, show q ≫ t = _ from ht q y u]
    simp [via]
  have he : t ≫ D.t = z ≫ f.obj := by
    apply (cancel_epi q).mp
    rw [← Category.assoc, show q ≫ t = _ from ht q y u]
    simp [via]
  let R : CrossIso d f := ⟨t, hs, he, by
    intro V i j h
    let k := pullback.fst (i ≫ x ≫ a) b
    let y' := pullback.snd (i ≫ x ≫ a) b
    have u' : k ≫ i ≫ x ≫ a = y' ≫ b := pullback.condition
    have hi := ht (k ≫ i) y' (by rw [Category.assoc, u'])
    have hj := ht (k ≫ j) y' (by rw [Category.assoc]; exact (congrArg (k ≫ ·) h.symm).trans u')
    apply (cancel_epi k).mp
    rw [crossLeft_pre, crossRight_pre]
    simp only [CrossLeft, CrossRight, hi, hj]
    exact r.via_square s _ _ _ _ _ _ _ _ _ _ _⟩
  have hR : ∀ {V : Scheme.{0}} (i : V ⟶ A) (j : V ⟶ B) (k : V ⟶ C)
      (l : i ≫ a = j ≫ b) (m : j ≫ b = k ≫ c), R.eval i k (l.trans m) = r.via s i j k l m := by
    intro V i j k l m
    change pullback.lift i k (l.trans m) ≫ t = _
    simpa only [x, z, pullback.lift_fst, pullback.lift_snd] using
      ht (pullback.lift i k (l.trans m)) j (by rw [← Category.assoc, pullback.lift_fst, l])
  refine ⟨R, hR, ?_⟩
  intro R' hR'
  apply eval_ext_of_lift b
  intro V i j k l m
  exact (hR' i j k l m).trans (hR i j k l m).symm

/-- Composition calculated by gluing along the intermediate cover. -/
def comp (r : CrossIso d e) (s : CrossIso e f) : CrossIso d f :=
  (r.existsUnique_comp s).exists.choose

theorem eval_comp (r : CrossIso d e) (s : CrossIso e f) (x : W ⟶ A) (y : W ⟶ B) (z : W ⟶ C)
    (u : x ≫ a = y ≫ b) (v : y ≫ b = z ≫ c) :
    (r.comp s).eval x z (u.trans v) = D.join (r.eval x y u) (s.eval y z v) (by simp) :=
  (r.existsUnique_comp s).exists.choose_spec x y z u v

end Composition

@[simp] theorem refl_comp [Etale a] [Surjective a] (r : CrossIso d e) : (refl d).comp r = r := by
  apply eval_ext
  intro V x y h
  refine ((refl d).eval_comp r x x y rfl h).trans ?_
  refine Eq.trans ?_ (GroupoidLaws.left (D := D) (r.eval x y h))
  exact Datum.join_congr (D := D) (by simp only [eval_refl, Datum.transport_refl,
    ← Category.assoc, eval_s]) rfl

@[simp] theorem comp_refl [Etale b] [Surjective b] (r : CrossIso d e) : r.comp (refl e) = r := by
  apply eval_ext
  intro V x y h
  refine (r.eval_comp (refl e) x y y h rfl).trans ?_
  refine Eq.trans ?_ (GroupoidLaws.right (D := D) (r.eval x y h))
  exact Datum.join_congr (D := D) rfl (by simp only [eval_refl, Datum.transport_refl,
    ← Category.assoc, eval_t])

/-- After lifting into both middle covers, associativity holds in the atlas. -/
theorem comp_assoc [Etale b] [Surjective b] [Etale c] [Surjective c]
    (r : CrossIso d e) (s : CrossIso e f) (t : CrossIso f g) :
    (r.comp s).comp t = r.comp (s.comp t) := by
  apply eval_ext_of_lift b
  intro V x y w l m
  let q := pullback.fst (y ≫ b) c
  let z := pullback.snd (y ≫ b) c
  have h : q ≫ y ≫ b = z ≫ c := pullback.condition
  have u : (q ≫ x) ≫ a = (q ≫ y) ≫ b := by
    rw [Category.assoc, Category.assoc]; exact congrArg (q ≫ ·) l
  have v : (q ≫ y) ≫ b = z ≫ c := by rw [Category.assoc, h]
  have k : z ≫ c = (q ≫ w) ≫ p := by rw [← h, Category.assoc]; exact congrArg (q ≫ ·) m
  apply (cancel_epi q).mp
  rw [pre_eval, pre_eval]
  refine ((r.comp s).eval_comp t _ z _ (u.trans v) k).trans ?_
  refine Eq.trans ?_ (r.eval_comp (s.comp t) _ _ _ u (v.trans k)).symm
  refine Eq.trans (Datum.join_congr (D := D) (h' := by simp) (r.eval_comp s _ _ _ u v) rfl) ?_
  refine Eq.trans (GroupoidLaws.assoc (D := D) _ _ _ _ (by simp)) ?_
  exact Datum.join_congr (D := D) rfl (s.eval_comp t _ _ _ v k).symm

/-- The outer lifts need not coincide. Their transition is recovered by right division. -/
@[simp] theorem comp_symm [Etale b] [Surjective b] (r : CrossIso d e) :
    r.comp r.symm = refl d := by
  apply eval_ext_of_lift b
  intro V x y x' u v
  have l : D.join (d.transport x x' (u.trans v)) (r.eval x' y v.symm) (by simp) = r.eval x y u := by
    refine (r.square x x' y y u v.symm (u.trans v)).trans ?_
    refine Eq.trans ?_ (GroupoidLaws.right (D := D) (r.eval x y u))
    exact Datum.join_congr (D := D) rfl (by simp only [Datum.transport_refl, ← Category.assoc, eval_t])
  refine (r.eval_comp r.symm x y x' u v).trans ?_
  rw [eval_refl]
  refine Eq.trans ?_ (join_divide (D := D) (d.transport x x' (u.trans v)) (r.eval x' y v.symm)
    (by simp))
  exact Datum.join_congr (D := D) l.symm (r.eval_symm y x' v)

@[simp] theorem symm_comp [Etale a] [Surjective a] (r : CrossIso d e) :
    r.symm.comp r = refl e := by
  apply eval_ext_of_lift a
  intro V y x y' u v
  have l : D.join (r.eval x y u.symm) (e.transport y y' (u.trans v)) (by simp) = r.eval x y' v := by
    refine (r.square x x y y' u.symm v rfl).symm.trans ?_
    refine Eq.trans ?_ (GroupoidLaws.left (D := D) (r.eval x y' v))
    exact Datum.join_congr (D := D) (by simp only [Datum.transport_refl, ← Category.assoc, eval_s]) rfl
  refine (r.symm.eval_comp r y x y' u v).trans ?_
  rw [eval_refl]
  refine Eq.trans ?_ (crossRatio_of_join (D := D) (r.eval x y u.symm)
    (e.transport y y' (u.trans v)) (by simp))
  exact Datum.join_congr (D := D) (r.eval_symm y x u) l.symm

/-! ## Compatibility of composition with change of base -/

section BaseChange
open BaseChange
variable {T : Scheme.{0}} (k : T ⟶ S)

omit [GroupoidLaws D] in
theorem forget_condition (x : W ⟶ pullback k a) (y : W ⟶ pullback k b)
    (h : x ≫ pullback.fst k a = y ≫ pullback.fst k b) :
    (x ≫ pullback.snd k a) ≫ a = (y ≫ pullback.snd k b) ≫ b := by
  rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
    ← Category.assoc, h, Category.assoc]

omit [GroupoidLaws D] in
/-- Projecting an evaluation on the pulled-back overlap forgets the new base coordinate. -/
theorem eval_baseChange_map (r : CrossIso d e) (x : W ⟶ pullback k a) (y : W ⟶ pullback k b)
    (h : x ≫ pullback.fst k a = y ≫ pullback.fst k b) :
    (r.baseChange k).eval x y h ≫ rMap k D =
      r.eval (x ≫ pullback.snd k a) (y ≫ pullback.snd k b) (forget_condition k x y h) := by
  rw [eval, Category.assoc, baseChange_arrow, ← Category.assoc, eval]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, forget_fst, left, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, forget_snd, right, pullback.lift_snd_assoc, pullback.lift_snd]

omit [GroupoidLaws D] in
private theorem eval_eq_of_map_eq {r s : CrossIso (d.baseChange k) (e.baseChange k)}
    (x : W ⟶ pullback k a) (y : W ⟶ pullback k b) (h : x ≫ pullback.fst k a = y ≫ pullback.fst k b)
    (l : r.eval x y h ≫ rMap k D = s.eval x y h ≫ rMap k D) : r.eval x y h = s.eval x y h := by
  refine arrow_ext k D ?_ l
  simp only [← s_base, ← Category.assoc, eval_s]

omit [GroupoidLaws D] in
@[simp] theorem baseChange_refl (d : Datum D a) :
    (refl d).baseChange k = refl (d.baseChange k) := by
  apply eval_ext
  intro V x y h
  apply eval_eq_of_map_eq k
  rw [eval_baseChange_map, eval_refl, eval_refl, Datum.baseChange_transport]

/-- Gluing the two restricted arrows agrees with restricting the glued arrow. -/
theorem baseChange_comp [Etale b] [Surjective b] (r : CrossIso d e) (s : CrossIso e f) :
    (r.comp s).baseChange k = (r.baseChange k).comp (s.baseChange k) := by
  apply eval_ext_of_lift (pullback.fst k b)
  intro V x y z u v
  apply eval_eq_of_map_eq k
  refine Eq.trans ?_ (congrArg (· ≫ rMap k D)
    ((r.baseChange k).eval_comp (s.baseChange k) x y z u v)).symm
  rw [eval_baseChange_map, join_map]
  refine (r.eval_comp s _ _ _ (forget_condition k x y u) (forget_condition k y z v)).trans ?_
  exact Datum.join_congr (D := D) (eval_baseChange_map k r x y u).symm
    (eval_baseChange_map k s y z v).symm

end BaseChange
end Bridge434.Cech.CrossIso

open Bridge434.Cech
namespace Positive.Output.Descent

variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]

/-- All surjective étale presentations, with their actual common-refinement arrows. -/
instance descentGroupoid : Groupoid.{0} (Descent D) where
  Hom X Y := CrossIso X.datum Y.datum
  id X := CrossIso.refl X.datum
  comp r s := CrossIso.comp r s
  id_comp r := CrossIso.refl_comp r
  comp_id r := CrossIso.comp_refl r
  assoc r s t := CrossIso.comp_assoc r s t
  inv r := CrossIso.symm r
  inv_comp r := CrossIso.symm_comp r
  comp_inv r := CrossIso.comp_symm r

/-- An actual cross arrow determines the entire isomorphism, including its inverse. -/
def crossIsoEquivIso (X Y : Descent D) : CrossIso X.datum Y.datum ≃ (X ≅ Y) where
  toFun r := ⟨r, r.symm, r.comp_symm, r.symm_comp⟩
  invFun i := i.hom
  left_inv _ := rfl
  right_inv _ := Iso.ext rfl

/-- The existing relation on presentations agrees with categorical isomorphism. -/
theorem cls_eq_iff_nonempty_iso (X Y : Descent D) : X.cls = Y.cls ↔ Nonempty (X ≅ Y) :=
  (cls_eq X Y).trans (crossIsoEquivIso X Y).nonempty_congr

/-- The objects of the Mathlib skeleton are exactly the previously defined classes. -/
def skeletonEquivClasses (D : Atlas S) [GroupoidLaws D] : Skeleton (Descent D) ≃ Classes D :=
  Quotient.congrRight (r := isIsomorphicSetoid (Descent D)) (r' := isoSetoid D)
    (fun X Y => (crossIsoEquivIso X Y).nonempty_congr.symm)

@[simp] theorem skeletonEquivClasses_toSkeleton (X : Descent D) :
    skeletonEquivClasses D (toSkeleton X) = X.cls := rfl

@[simp] theorem skeletonEquivClasses_symm_cls (X : Descent D) :
    (skeletonEquivClasses D).symm X.cls = toSkeleton X := rfl

/-! ## The restriction functor and its image -/

open OAI.NumberTheory.Transcendence
variable {T : Scheme.{0}} (k : T ⟶ S)

/-- Pull back both the atlas and each presenting cover along any base morphism. -/
def restrictionFunctor : Descent D ⥤ Descent (D.baseChange k) where
  obj X := X.pull k
  map r := CrossIso.baseChange r k
  map_id X := CrossIso.baseChange_refl k X.datum
  map_comp r s := CrossIso.baseChange_comp k r s

/-- On the skeleton this is the original restriction of classes. -/
theorem restrictionFunctor_mapSkeleton (X : Skeleton (Descent D)) :
    skeletonEquivClasses (D.baseChange k) ((restrictionFunctor (D := D) k).mapSkeleton.obj X) =
      restrict k (skeletonEquivClasses D X) := by
  rw [← toSkeleton_fromSkeleton_obj X, Functor.mapSkeleton_obj_toSkeleton,
    skeletonEquivClasses_toSkeleton, skeletonEquivClasses_toSkeleton, restrict_cls]
  rfl

/-- Eligibility is categorical essential image, allowing arbitrary presentations over `T`. -/
theorem eligible_iff_essImage (Y : Descent (D.baseChange k)) :
    Y.cls ∈ eligible D k ↔ (restrictionFunctor (D := D) k).essImage Y := by
  rw [eligible_iff]
  exact exists_congr fun X => (crossIsoEquivIso (X.pull k) Y).nonempty_congr

instance restrictionFunctor_faithful [Flat k] [Surjective k] :
    (restrictionFunctor (D := D) k).Faithful where
  map_injective {_ _} {r s} := (CrossIso.baseChange_eq_iff k r s).mp

/-- The integral lifting property gives an explicit inverse on each hom-set. -/
def restrictionFullyFaithful [QuasiCompact k] [QuasiSeparated k] (hk : IntegralLLP k) :
    (restrictionFunctor (D := D) k).FullyFaithful where
  preimage {X Y} := (integralDescentIsoEquiv hk X.datum Y.datum).symm
  map_preimage {X Y} := (integralDescentIsoEquiv hk X.datum Y.datum).apply_symm_apply
  preimage_map {X Y} := (integralDescentIsoEquiv hk X.datum Y.datum).symm_apply_apply

/-- In particular restriction from an open in a normal affine domain to its
fraction field is fully faithful, with no separate lifting assumption. -/
def genericRestrictionFullyFaithful {R K : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {V : (Spec (CommRingCat.of R)).Opens} {D : Atlas V.toScheme} [GroupoidLaws D]
    (η : Spec (CommRingCat.of K) ⟶ V.toScheme)
    (h : η ≫ V.ι = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    (restrictionFunctor (D := D) η).FullyFaithful := by
  obtain ⟨hη, hqc, hqs⟩ := generic_open_properties V η h
  exact restrictionFullyFaithful η hη

end Positive.Output.Descent
end
