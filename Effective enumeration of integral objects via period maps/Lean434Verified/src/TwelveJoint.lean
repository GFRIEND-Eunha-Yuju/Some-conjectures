import TwelveGeneric
import TwelveAtlasStack

/-!
# Example 5.2 on the essential image of restriction

The complex point is evaluated on the rational input itself. Restriction,
Čech descent and the local period charts all compute the same invariant.
-/

noncomputable section
namespace Q478.Twelve.TwelveJoint

open CategoryTheory TwelveStack TwelveGeneric TwelvePeriodStack TwelveAtlasStack
open LegendrePeriod WeightOne Set UpperHalfPlane
open scoped UpperHalfPlane

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- The actual map induced by restricting the action to rational test rings. -/
def restrictionEquiv : StackClasses ≃ TwelveGeneric.Classes := by
  refine Equiv.ofBijective (Quotient.lift
    (fun X ↦ classOf (restriction.obj (asObject X)))
    (fun X Y h ↦ Quotient.sound ((generic_iff X Y).mpr h))) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro X Y h
    exact (stackClass_iff X Y).mpr ((generic_iff X Y).mp (Quotient.exact h))
  · intro y
    refine Quotient.inductionOn y ?_
    intro Y
    obtain ⟨X, h⟩ := Y.property
    exact ⟨stackClass X, Quotient.sound h⟩

theorem restriction_obj (X : StackPair) :
    restrictionEquiv (stackClass X) = classOf (restriction.obj (asObject X)) := rfl

def schemeEquiv : TwelveDescent.Classes ≃ TwelveGeneric.Classes :=
  descentEquiv.symm.trans restrictionEquiv

/-- In particular the section and affine cover used to read the object drop out. -/
theorem scheme_cech (C : CechAtlas) :
    schemeEquiv (TwelveDescent.classOf C.presentation) =
      classOf (restriction.obj (asObject C.X)) :=
  congrArg restrictionEquiv C.class_bridge

/-- On the generic side no lift to an integral object enters this definition. -/
def parameter : TwelveGeneric.Classes → Atlas :=
  Quotient.lift (fun Y : Extendible ↦ complexPoint Y.val.1)
    (fun _ _ h ↦ congrArg complexPoint h.1)

def integralSkeleton : TwelveGeneric.Classes ≃ TwelvePeriodStack.Classes :=
  restrictionEquiv.symm.trans stackSkeletonEquiv

theorem integralSkeleton_obj (X : StackPair) :
    integralSkeleton (classOf (restriction.obj (asObject X))) = toSkeleton (asObject X) := by
  rw [← restriction_obj, integralSkeleton, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Complexification commutes with restriction even for non-affine input functors. -/
theorem specialize_eq (s : TwelveGeneric.Classes) :
    specialize (integralSkeleton s) = parameter s := by
  obtain ⟨x, rfl⟩ := restrictionEquiv.surjective s
  refine Quotient.inductionOn x ?_
  intro X
  change specialize (integralSkeleton (classOf (restriction.obj (asObject X)))) = _
  rw [integralSkeleton_obj, specialize_obj]
  rfl

/-- Classification by the actual point of the modular fibre and the dyadic twist. -/
def periodEquiv : TwelveGeneric.Classes ≃ Special × TorsorClasses :=
  integralSkeleton.trans stackPeriodEquiv

theorem periodEquiv_point (Y : Extendible) :
    (periodEquiv (classOf Y)).1.val = complexPoint Y.val.1 := specialize_eq _

theorem periodEquiv_obj (X : StackPair) :
    periodEquiv (classOf (restriction.obj (asObject X))) =
      (pointEquiv X.1, Quotient.mk torsorSetoid X.2) := by
  rw [periodEquiv, Equiv.trans_apply, integralSkeleton_obj]
  exact Prod.ext (Subtype.ext (specialize_obj X)) (twist_obj X)

/-- The very same invariant on an arbitrary scheme presentation can be read
on any faithfully flat affine refinement, using its geometric transition. -/
theorem periodEquiv_scheme (P : TwelveDescent.Presentation) {A : Type} [CommRing A]
    [Algebra DyadicInt A] [Module.FaithfullyFlat DyadicInt A] (x : TwelveDescent.Test P.f A) :
    periodEquiv (schemeEquiv (TwelveDescent.classOf P)) =
      (pointEquiv P.point, torsorEquiv.symm (TwelveDescent.invariant (P.datum.read x))) := by
  rw [periodEquiv, schemeEquiv, integralSkeleton, stackPeriodEquiv, integral]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [descentEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  change (Equiv.prodCongr pointEquiv torsorEquiv.symm) (TwelveDescent.value P) = _
  rw [TwelveDescent.value_eq P x]
  rfl

theorem twelve_by_generic_period : Nat.card TwelveGeneric.Classes = 12 := by
  rw [Nat.card_congr periodEquiv, Nat.card_prod, special_card, four_torsors]

/-! ## Recognizing an input before taking the quotient -/

/-- The test is on the action of the input, independently of its base point. -/
def FourTwists (T : GenericAction) : Prop :=
  ∃ a : DyadicIntˣ, (((a : DyadicInt) : ℚ) ∈ ({1, -1, 2, -2} : Set ℚ)) ∧
    Nonempty (GenericIso (restrict (roots a)) T)

/-- No representability or integrality witness is needed for the generic input. -/
theorem extends_iff_period (Y : GenericPair) :
    Extends Y ↔ atlasPeriod (complexPoint Y.1) = special ∧ FourTwists Y.2 := by
  constructor
  · intro h
    obtain ⟨p, hp, _⟩ := (extends_iff_unique Y).mp h
    obtain ⟨he, hi⟩ := hp
    change genericPoint (entry p).1 = Y.1 at he
    let hv := integral_listed_valid _ _ p.property
    refine ⟨(TwelvePeriodStack.extends_iff _).mp ⟨(entry p).1, he⟩, hv.2.1.choose, ?_, hi⟩
    rw [hv.2.1.choose_spec]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ((mem_iff _ _).mp p.property).2
  · rintro ⟨hp, a, _, i⟩
    obtain ⟨f, hf⟩ := (TwelvePeriodStack.extends_iff _).mpr hp
    exact ⟨(f, kummer a), hf, i⟩

/-- Any chart through the input point gives the same test. -/
theorem extends_iff_chart (Y : GenericPair) (C : Chart) (hc : complexPoint Y.1 ∈ patch C) :
    Extends Y ↔ modularJ (C.lift (coord (complexPoint Y.1))) = 1728 ∧ FourTwists Y.2 := by
  have h := (C.projects hc).trans (atlasPeriod_coord (complexPoint Y.1)).symm
  rw [extends_iff_period, ← h, ← quotientJ.injective.eq_iff, quotientJ_orbit, special,
    Homeomorph.apply_symm_apply]

/-- A scheme presentation realizes an arbitrary generic action by restriction. -/
def Realizes (P : TwelveDescent.Presentation) (Y : GenericPair) : Prop :=
  ∃ X : StackPair, stackClassOf P = stackClass X ∧ Same (fibre X) Y

theorem realizes_iff_of_class (P : TwelveDescent.Presentation) (X : StackPair)
    (h : stackClassOf P = stackClass X) (Y : GenericPair) :
    Realizes P Y ↔ Same (fibre X) Y := by
  constructor
  · rintro ⟨Z, hz, hi⟩
    exact same_equivalence.trans ((generic_iff X Z).mpr
      ((stackClass_iff X Z).mp (h.symm.trans hz))) hi
  · exact fun hi ↦ ⟨X, h, hi⟩

theorem realizes_cech (C : CechAtlas) (Y : GenericPair) :
    Realizes C.presentation Y ↔ Same (fibre C.X) Y :=
  realizes_iff_of_class _ _ C.class_bridge _

/-- All the scheme presentations of the input form precisely the indicated
Čech class. This detects the rational isomorphism class in both directions. -/
theorem row_iff_presentations (p : AffineEntry) (Y : GenericPair) :
    Same (fibre (entry p)) Y ↔ ∀ P : TwelveDescent.Presentation,
      Realizes P Y ↔ TwelveDescent.classOf P = TwelveDescent.listed p := by
  have hrow : stackClass (entry p) = descentEquiv.symm (TwelveDescent.listed p) :=
    descentEquiv.eq_symm_apply.mpr (descentEquiv_listed p)
  constructor
  · intro h P
    have hc : TwelveDescent.classOf P = TwelveDescent.listed p ↔
        stackClassOf P = stackClass (entry p) := by
      rw [hrow, stackClassOf, descentEquiv.symm.injective.eq_iff]
    rw [hc]
    constructor
    · rintro ⟨X, hx, hy⟩
      exact hx.trans ((stackClass_iff _ _).mpr ((generic_iff _ _).mp
        (same_equivalence.trans hy (same_equivalence.symm h))))
    · exact fun he ↦ ⟨entry p, he, h⟩
  · intro hall
    let P := (cechOf (entry p)).presentation
    have hp := (hall P).mpr (cechOf_listed p)
    exact (realizes_iff_of_class P (entry p) (by
      rw [stackClassOf, show TwelveDescent.classOf P = _ from cechOf_listed p, ← hrow]) Y).mp hp

/-- The local lift and the four possible actions classify the entire set of
integral presentations of the given generic input, including non-affine covers. -/
theorem example_5_2_joint (Y : GenericPair) :
    ((∃ C : Chart, complexPoint Y.1 ∈ patch C ∧
        modularJ (C.lift (coord (complexPoint Y.1))) = 1728) ∧ FourTwists Y.2) ↔
      ∃! p : AffineEntry, ∀ P : TwelveDescent.Presentation,
        Realizes P Y ↔ TwelveDescent.classOf P = TwelveDescent.listed p := by
  refine Iff.trans ?_ ((extends_iff_unique Y).trans
    (existsUnique_congr fun p ↦ row_iff_presentations p Y))
  constructor
  · rintro ⟨⟨C, hc, hj⟩, ht⟩
    exact (extends_iff_chart Y C hc).mpr ⟨hj, ht⟩
  · intro h
    obtain ⟨C, hc⟩ := mem_iUnion.mp (show complexPoint Y.1 ∈ ⋃ C : Chart, patch C by
      rw [local_lifting.cover]; exact mem_univ _)
    obtain ⟨hj, ht⟩ := (extends_iff_chart Y C hc).mp h
    exact ⟨⟨C, hc, hj⟩, ht⟩

/-! ## Direct comparison on a refinement and local multiplicities -/

open TorsorAtlas KummerCover

section Refinement
variable (P : TwelveDescent.Presentation) {A : Type} [CommRing A] [Algebra DyadicInt A]
  [Module.FaithfullyFlat DyadicInt A] (x : TwelveDescent.Test P.f A)

/-- A frame for the actual transition supplies the integral object whose
restriction must be compared. Equality is tested at the original complex point. -/
theorem realizes_iff_frame (Y : GenericPair) (a : DyadicIntˣ) (u : Frame A (a : DyadicInt))
    (hu : P.datum.read x = u.cocycle) :
    Realizes P Y ↔ complexPoint (genericPoint P.point) = complexPoint Y.1 ∧
      Nonempty (GenericIso (restrict (roots a)) Y.2) := by
  let X : StackPair := (P.point, kummer a)
  have h : stackClassOf P = stackClass X := by
    apply restrictionEquiv.injective
    apply periodEquiv.injective
    change periodEquiv (schemeEquiv (TwelveDescent.classOf P)) =
      periodEquiv (classOf (restriction.obj (asObject X)))
    rw [periodEquiv_scheme P x, hu, TwelveDescent.invariant_frame, periodEquiv_obj]
    refine Prod.ext rfl ?_
    apply torsorEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (kummer_class a).symm
  rw [realizes_iff_of_class P X h]
  have hi : Function.Injective complexPoint := fun f g he ↦
    rational_legendre_point_ext (Rat.cast_injective (α := ℂ) (congrArg coord he))
  rw [hi.eq_iff]
  rfl

/-- Effective descent removes the need to give a Kummer frame or a rational
coordinate algebra. This works on each faithfully flat refinement separately. -/
theorem realizes_iff_refinement (Y : GenericPair) :
    Realizes P Y ↔ complexPoint (genericPoint P.point) = complexPoint Y.1 ∧
      ∃ a : DyadicIntˣ, ∃ u : Frame A (a : DyadicInt), P.datum.read x = u.cocycle ∧
        Nonempty (GenericIso (restrict (roots a)) Y.2) := by
  constructor
  · intro h
    obtain ⟨a, u, _, _, hu, _⟩ := TorsorDescent.dyadic_descent (P.datum.read x)
    obtain ⟨he, hi⟩ := (realizes_iff_frame P x Y a u hu).mp h
    exact ⟨he, a, u, hu, hi⟩
  · rintro ⟨he, a, u, hu, hi⟩
    exact (realizes_iff_frame P x Y a u hu).mpr ⟨he, hi⟩

end Refinement

/-- Every marking over 1728 is attained on the given generic class. -/
theorem generic_lift_iff (s : TwelveGeneric.Classes) (z : ℍ) :
    (∃ C : Chart, parameter s ∈ patch C ∧ flag C (parameter s) = line z) ↔
      modularJ z = 1728 := by
  rw [← specialize_eq]
  exact stack_lift_iff _ _

open scoped Classical in
/-- The four-to-one count and the empty fibres together, with no hypothesis
on the chosen complex point. -/
theorem generic_point_count (x : Atlas) :
    Nat.card {s : TwelveGeneric.Classes // parameter s = x} =
      if atlasPeriod x = special then 4 else 0 := by
  split_ifs with hx
  · refine (Nat.card_congr ?_).trans (four_over x hx)
    exact Equiv.subtypeEquiv integralSkeleton fun s ↦ by rw [specialize_eq]
  · have : IsEmpty {s : TwelveGeneric.Classes // parameter s = x} :=
      ⟨fun s ↦ hx (by rw [← s.property, ← specialize_eq, specialize_period])⟩
    exact Nat.card_of_isEmpty

open scoped Classical in
/-- Exact size on the essential image for an arbitrary chart and marking.
A local flag of a different modular value cannot meet the arithmetic image. -/
theorem generic_local_count (C : Chart) (z : ℍ) :
    Nat.card {s : TwelveGeneric.Classes // parameter s ∈ patch C ∧
      flag C (parameter s) = line z} =
      if modularJ z = 1728 then {x ∈ patch C | flag C x = line z}.ncard * 4 else 0 := by
  split_ifs with hz
  · refine (Nat.card_congr ?_).trans (local_fourfold C z hz)
    exact Equiv.subtypeEquiv integralSkeleton fun s ↦ by rw [specialize_eq]
  · have : IsEmpty {s : TwelveGeneric.Classes // parameter s ∈ patch C ∧
        flag C (parameter s) = line z} :=
      ⟨fun s ↦ hz ((generic_lift_iff s.val z).mp ⟨C, s.property⟩)⟩
    exact Nat.card_of_isEmpty

/-! ## Horizontal lifts and arrows on the generic groupoid -/

open Filter Topology Matrix.SpecialLinearGroup QuadraticAlgebra Q478.Hodge.HodgeGrading
open scoped MatrixGroups

/-- The same chart must lift the period at the given rational parameter,
be horizontal there and have discrete finite flag fibre there. -/
def HorizontalMarking (x : Atlas) (z : ℍ) : Prop :=
  ∃ C : Chart, x ∈ patch C ∧ C.lift (coord x) = z ∧ orbit z = atlasPeriod x ∧
    AnalyticOnNhd ℂ (fun t ↦ (C.lift t : ℂ)) C.domain ∧ Polarized (flag C x) ∧
    HasSectionsAt (filtration C.lift) (coord x) ∧ HorizontalAt (filtration C.lift) (coord x) ∧
    {y ∈ patch C | flag C y = line z}.Finite ∧ {y ∈ patch C | flag C y = line z}.ncard ≤ 6 ∧
    IsDiscrete {y ∈ patch C | flag C y = line z}

theorem horizontal_iff (s : TwelveGeneric.Classes) (z : ℍ) :
    HorizontalMarking (parameter s) z ↔ modularJ z = 1728 := by
  rw [← generic_lift_iff s z]
  constructor
  · rintro ⟨C, hc, he, _⟩
    exact ⟨C, hc, congrArg line he⟩
  · rintro ⟨C, hc, he⟩
    have hl : C.lift (coord (parameter s)) = z := line_injective he
    obtain ⟨_, _, ha, hh⟩ := local_lifting.charts C
    obtain ⟨ho, hp, _, hs, ht⟩ := hh _ hc
    exact ⟨C, hc, hl, hl ▸ ho, ha, hp, hs, ht, local_lifting.discrete C (line z)⟩

open scoped Classical in
/-- Count isomorphism classes in the generic groupoid with a prescribed
horizontal period marking. The chart may depend on the object. -/
theorem twelve_horizontal (z : ℍ) :
    Nat.card {s : Skeleton Extendible // HorizontalMarking (parameter (skeletonEquiv s)) z} =
      if modularJ z = 1728 then 12 else 0 := by
  split_ifs with hz
  · let e : {s : Skeleton Extendible // HorizontalMarking (parameter (skeletonEquiv s)) z} ≃
        TwelveGeneric.Classes := (Equiv.subtypeUnivEquiv (fun s ↦
          (horizontal_iff (skeletonEquiv s) z).mpr hz)).trans skeletonEquiv
    exact (Nat.card_congr e).trans twelve_by_generic_period
  · have : IsEmpty {s : Skeleton Extendible // HorizontalMarking (parameter (skeletonEquiv s)) z} :=
      ⟨fun s ↦ hz ((horizontal_iff _ z).mp s.property)⟩
    exact Nat.card_of_isEmpty

local instance complexCompat : Compat DyadicInt ℚ ℂ :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem generic_frame (X : Extendible) : Nonempty (X.val.2.obj ℂ) := by
  obtain ⟨Z, _, ⟨e⟩⟩ := X.property
  obtain ⟨v⟩ := complex_frame Z.2
  exact ⟨e.app ℂ v⟩

private theorem principal (Y : Extendible) (w t : Y.val.2.obj ℂ) :
    ∃! u : ℂ, ∃ hu : u ^ 2 = 1, Y.val.2.act u hu w = t := by
  obtain ⟨Z, _, ⟨e⟩⟩ := Y.property
  obtain ⟨u, ⟨hu, he⟩, huniq⟩ := Z.2.action.principal (e.symm.app ℂ w) (e.symm.app ℂ t)
  refine ⟨u, ⟨hu, (e.symm.app ℂ).injective ((e.symm.equivariant u hu w).trans he)⟩, ?_⟩
  rintro v ⟨hv, h⟩
  exact huniq v ⟨hv, (e.symm.equivariant v hv w).symm.trans (congrArg (e.symm.app ℂ) h)⟩

/-- An actual generic arrow between arbitrary extendible actions determines,
for any frames, a unique arrow of the analytic atlas. The transporter is
computed on that very arrow and its two ends carry the period transition. -/
theorem generic_framed_transition {X Y : Extendible} (e : X ⟶ Y)
    (v : X.val.2.obj ℂ) (w : Y.val.2.obj ℂ) :
    ∃! r : Arrow, source r = complexPoint X.val.1 ∧ target r = complexPoint Y.val.1 ∧
      Y.val.2.act (r ω) (sign_sq r) w = e.2.app ℂ v ∧
      ∀ C D : Chart, source r ∈ patch C → target r ∈ patch D →
        ∃ g : 𝒮ℒ, (flag C (source r)).map (act g) = flag D (target r) ∧
          ∀ᶠ x in 𝓝 (source r), (flag C x).map (act g) = flag D x := by
  obtain ⟨u, ⟨hu, ht⟩, huniq⟩ := principal Y w (e.2.app ℂ v)
  let x := complexPoint X.val.1
  refine ⟨arrow x u hu, ⟨source_arrow _ _ _, (source_arrow _ _ _).trans
      (congrArg complexPoint e.1.down), ?_, local_lifting.arrows _⟩, ?_⟩
  · exact (show ∀ (a : ℂ) (ha : a ^ 2 = 1), a = u → Y.val.2.act a ha w = e.2.app ℂ v from
        by rintro a ha rfl; exact ht) _ _ (arrow_omega _ _ _)
  · rintro r ⟨hr, _, he, _⟩
    exact arrow_ext (hr.trans (source_arrow _ _ _).symm)
      ((huniq (r ω) ⟨sign_sq r, he⟩).trans (arrow_omega _ _ _).symm)

/-! ## Computing the comparison on the output list -/

theorem scheme_listed (p : AffineEntry) :
    schemeEquiv (TwelveDescent.listed p) = TwelveGeneric.listed p := by
  rw [← descentEquiv_listed, schemeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem listed_coord (p : AffineEntry) :
    coord (parameter (TwelveGeneric.listed p)) = (p.val.1 : ℂ) := by
  rw [← specialize_eq]
  change coord (specialize (integralSkeleton (classOf (restriction.obj (asObject (entry p)))))) = _
  rw [integralSkeleton_obj]
  exact row_coord p

/-- For a rational affine input, the scheme comparison is exactly the
period-and-twist comparison, without assuming eligibility. -/
theorem realizes_affine_iff (P : TwelveDescent.Presentation) (Y : RationalAffinePair) :
    Realizes P (affine Y) ↔ Matches (stackSkeletonEquiv (stackClassOf P)) Y := by
  obtain ⟨p, h, _⟩ := presentation_has_unique_stack_row P
  rw [realizes_iff_of_class P (entry p) h, h]
  change Same (fibre (entry p)) (affine Y) ↔ Matches (row p) Y
  rw [matches_row, ← affine_iso_iff]
  exact ⟨fun k ↦ same_equivalence.trans (same_equivalence.symm (row_affine p)) k,
    fun k ↦ same_equivalence.trans (row_affine p) k⟩

/-- The parameter is tested in the analytic atlas. The torsor comparison
uses the rational point functor of the output equation, on all test algebras. -/
theorem row_iff_coord_action (p : AffineEntry) (Y : GenericPair) :
    Same (fibre (entry p)) Y ↔ coord (complexPoint Y.1) = (p.val.1 : ℂ) ∧
      Nonempty (GenericIso (points (listedAffinePair p).val.torsor) Y.2) := by
  have hp : coord (complexPoint (fibre (entry p)).1) = (p.val.1 : ℂ) := listed_coord p
  constructor
  · intro h
    exact ⟨(congrArg (fun f ↦ coord (complexPoint f)) h.1).symm.trans hp,
      (same_equivalence.trans (same_equivalence.symm (row_affine p)) h).2⟩
  · rintro ⟨he, hi⟩
    have ht : (fibre (entry p)).1 = Y.1 := rational_legendre_point_ext
      (Rat.cast_injective (α := ℂ) (hp.trans he.symm))
    exact same_equivalence.trans (row_affine p) ⟨(row_affine p).1.symm.trans ht, hi⟩

/-- Horizontal local period recognition and the explicit output test for a
completely arbitrary generic pair. Neither side asks for an integral model. -/
theorem horizontal_classification (Y : GenericPair) :
    ((∃ z : ℍ, modularJ z = 1728 ∧ HorizontalMarking (complexPoint Y.1) z) ∧ FourTwists Y.2) ↔
      ∃! p : AffineEntry, coord (complexPoint Y.1) = (p.val.1 : ℂ) ∧
        Nonempty (GenericIso (points (listedAffinePair p).val.torsor) Y.2) := by
  refine Iff.trans ?_ ((extends_iff_unique Y).trans
    (existsUnique_congr fun p ↦ row_iff_coord_action p Y))
  constructor
  · rintro ⟨⟨z, hz, C, hc, he, _⟩, ht⟩
    exact (extends_iff_chart Y C hc).mpr ⟨(congrArg modularJ he).trans hz, ht⟩
  · intro h
    obtain ⟨⟨C, hc, hz⟩, ht⟩ := (example_5_2_joint Y).mpr
      ((existsUnique_congr fun p ↦ row_iff_presentations p Y).mp ((extends_iff_unique Y).mp h))
    exact ⟨⟨_, hz, (horizontal_iff (classOf ⟨Y, h⟩) _).mpr hz⟩, ht⟩

#print axioms example_5_2_joint
#print axioms periodEquiv_scheme
#print axioms realizes_iff_refinement
#print axioms generic_local_count
#print axioms twelve_horizontal
#print axioms generic_framed_transition
#print axioms realizes_affine_iff
#print axioms horizontal_classification

end Q478.Twelve.TwelveJoint
