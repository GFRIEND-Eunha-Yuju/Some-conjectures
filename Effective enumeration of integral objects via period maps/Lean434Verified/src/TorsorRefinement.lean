import Q478.TorsorAtlas

/-!
# Refining the Kummer atlas of Example 5.2

Pullback acts on the actual double-overlap arrows. Compatible changes of frame
are controlled by scalars on the base, including over disconnected covers.
The comparison of two presentations allows different maps to the refinement.
`twelve_refinement` counts the classes on any finite faithfully flat refinement
of the original splitting cover. `twelve_presentations` takes the quotient over
all finite étale faithfully flat covers, with no splitting map in the input.
-/

namespace Q478.Twelve.TorsorRefinement

noncomputable section

open TorsorAtlas KummerCover
open scoped TensorProduct

universe u

section Pullback

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U] {a b : R}

/-- The map on the coordinate rings of the two double intersections. -/
def doubleMap (f : S →ₐ[R] T) : S ⊗[R] S →ₐ[R] T ⊗[R] T :=
  pairMap (Algebra.TensorProduct.includeLeft.comp f) (Algebra.TensorProduct.includeRight.comp f)

theorem doubleMap_tmul (f : S →ₐ[R] T) (x y : S) :
    doubleMap f (x ⊗ₜ[R] y) = f x ⊗ₜ[R] f y := by
  simp only [doubleMap, pairMap, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem pairMap_doubleMap (f : S →ₐ[R] T) (i j : T →ₐ[R] U) (z : S ⊗[R] S) :
    pairMap i j (doubleMap f z) = pairMap (i.comp f) (j.comp f) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul x y => rw [doubleMap_tmul]; simp only [pairMap, Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply]

/-- Pullback of an arbitrary μ₂-valued cocycle, before passing to isomorphism classes. -/
def pull (f : S →ₐ[R] T) (c : Cocycle R S) : Cocycle R T where
  arrow := c.arrow.pull (doubleMap f)
  law U _ _ i j k := by
    simp only [Frame.pull, image_val, pairMap_doubleMap]
    exact c.law U (i.comp f) (j.comp f) (k.comp f)

theorem pull_id (c : Cocycle R S) : pull (AlgHom.id R S) c = c := by
  apply Cocycle.ext
  apply Frame.ext
  apply Units.ext
  change doubleMap (AlgHom.id R S) (c.arrow.unit : S ⊗[R] S) = _
  generalize (c.arrow.unit : S ⊗[R] S) = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul x y => exact doubleMap_tmul _ _ _

theorem pull_comp (f : S →ₐ[R] T) (g : T →ₐ[R] U) (c : Cocycle R S) :
    pull g (pull f c) = pull (g.comp f) c := by
  apply Cocycle.ext
  apply Frame.ext
  apply Units.ext
  change doubleMap g (doubleMap f (c.arrow.unit : S ⊗[R] S)) = doubleMap (g.comp f) _
  generalize (c.arrow.unit : S ⊗[R] S) = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul x y => rw [doubleMap_tmul, doubleMap_tmul, doubleMap_tmul]; rfl

/-- The original transition ratio pulls back to the ratio of the pulled-back roots. -/
theorem pull_frame (f : S →ₐ[R] T) (x : Frame S a) :
    pull f x.cocycle = (x.pull f).cocycle := by
  apply Cocycle.ext
  apply Frame.ext
  let l : T →ₐ[R] T ⊗[R] T := Algebra.TensorProduct.includeLeft
  let r : T →ₐ[R] T ⊗[R] T := Algebra.TensorProduct.includeRight
  change image (pairMap (l.comp f) (r.comp f)) (overlap R x.unit) = ratio (image f x.unit) l r
  rw [overlap_pull]
  rfl

/-- Two explicit Kummer cocycles may come from different covers. Already on any
one common faithfully flat refinement, their diagram detects the base isomorphism. -/
theorem kummer_common_iff [Module.FaithfullyFlat R U] (f : S →ₐ[R] U) (g : T →ₐ[R] U)
    (x : Frame S a) (y : Frame T b) :
    (pull f x.cocycle).IsIso (pull g y.cocycle) ↔ KummerIso a b := by
  rw [pull_frame, pull_frame]
  exact Cocycle.isIso_iff (x := x.pull f) (y := y.pull g) rfl rfl

end Pullback

section Effective

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R S] [Module.FaithfullyFlat R S]

/-- Finite flat modules over the PID are free, so no basis is needed as input. -/
theorem effective (c : Cocycle R S) : ∃ a : Rˣ, ∃ x : Frame S (a : R), c = x.cocycle := by
  have : Module.Free R S := inferInstance
  obtain ⟨a, x, hx⟩ := c.effective
  exact ⟨a, x, Cocycle.ext hx⟩

end Effective

/-! ## Descent of individual isomorphisms -/

section Changes

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  {a b : R}

/-- The coordinate of the change of frame induced by rescaling over the base. -/
def scale (x : Frame S a) (y : Frame S b) (q : Rˣ) : Sˣ :=
  x.unit / (y.unit * scalar S q)

theorem image_scale (f : S →ₐ[R] T) (x : Frame S a) (y : Frame S b) (q : Rˣ) :
    image f (scale x y q) = scale (x.pull f) (y.pull f) q := by
  have h : image f (scalar S q) = scalar T q := Units.ext (f.commutes _)
  rw [scale, map_div, map_mul, h]
  rfl

variable [Module.FaithfullyFlat R S]

theorem scale_sq_iff (x : Frame S a) (y : Frame S b) (q : Rˣ) :
    scale x y q ^ 2 = 1 ↔ a = b * (q : R) ^ 2 := by
  rw [scale, div_pow, div_eq_one, ← Units.val_inj, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, x.sq, y.sq, scalar_val,
    ← map_pow, ← map_mul, (FaithfulSMul.algebraMap_injective R S).eq_iff]

theorem scale_injective (x : Frame S a) (y : Frame S b) : Function.Injective (scale x y) := by
  intro p q h
  have h' : scalar S p = scalar S q := mul_left_cancel (div_right_inj.mp h)
  exact Units.ext (FaithfulSMul.algebraMap_injective R S (congrArg Units.val h'))

/-- Every commuting square of the scheme arrows comes from a base rescaling. -/
theorem compatible_scale_iff (x : Frame S a) (y : Frame S b) (w : Frame S (1 : R)) :
    Compatible x y w ↔ ∃ q : Rˣ, w.unit = scale x y q := by
  rw [compatible_iff]
  constructor
  · intro h
    have he : overlap R (x.unit / (y.unit * w.unit)) = 1 := by
      rw [map_div, map_mul, h, div_self']
    obtain ⟨q, hq⟩ := (overlap_one_iff _).mp he
    refine ⟨q, (div_eq_iff_eq_mul'.mpr ?_).symm⟩
    rw [div_eq_iff_eq_mul'.mp hq, mul_assoc, mul_assoc, mul_comm w.unit]
  · rintro ⟨q, hq⟩
    rw [hq, scale, map_div, map_mul, overlap_scalar, mul_one, mul_div_cancel]

variable [Module.FaithfullyFlat R T]

/-- The refining homomorphism need not be injective. A compatible change on the
refinement comes from a unique compatible change on the original cover. -/
theorem change_unique (f : S →ₐ[R] T) (x : Frame S a) (y : Frame S b)
    (v : Frame T (1 : R)) (hv : Compatible (x.pull f) (y.pull f) v) :
    ∃! w : Frame S (1 : R), Compatible x y w ∧ w.pull f = v := by
  obtain ⟨q, hq⟩ := (compatible_scale_iff _ _ _).mp hv
  have hs : scale x y q ^ 2 = 1 := by
    apply (scale_sq_iff x y q).mpr
    apply (scale_sq_iff (x.pull f) (y.pull f) q).mp
    rw [← hq]
    exact Units.ext (v.sq.trans (map_one _))
  let w : Frame S (1 : R) := ⟨scale x y q, by rw [map_one]; exact congrArg Units.val hs⟩
  refine ⟨w, ⟨(compatible_scale_iff x y w).mpr ⟨q, rfl⟩,
    Frame.ext ((image_scale f x y q).trans hq.symm)⟩, ?_⟩
  rintro w' ⟨hw', h'⟩
  obtain ⟨p, hp⟩ := (compatible_scale_iff _ _ _).mp hw'
  have he : p = q := by
    apply scale_injective (x.pull f) (y.pull f)
    rw [← image_scale, ← hp, ← hq, ← h']
    rfl
  exact Frame.ext (hp.trans (congrArg (scale x y) he))

/-- Full faithfulness on the actual changes of frame for arbitrary cocycles. -/
theorem pull_change_unique [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R S]
    (f : S →ₐ[R] T) (c d : Cocycle R S) (v : Frame T (1 : R))
    (hv : ChangeSquare (pull f c).arrow (pull f d).arrow v) :
    ∃! w : Frame S (1 : R), ChangeSquare c.arrow d.arrow w ∧ w.pull f = v := by
  obtain ⟨a, x, rfl⟩ := effective c
  obtain ⟨b, y, rfl⟩ := effective d
  rw [pull_frame, pull_frame] at hv
  exact change_unique f x y v hv

/-- Pullback also preserves each individual commuting square. -/
theorem pull_change [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R S]
    (f : S →ₐ[R] T) (c d : Cocycle R S) (w : Frame S (1 : R))
    (hw : ChangeSquare c.arrow d.arrow w) :
    ChangeSquare (pull f c).arrow (pull f d).arrow (w.pull f) := by
  obtain ⟨a, x, rfl⟩ := effective c
  obtain ⟨b, y, rfl⟩ := effective d
  obtain ⟨q, hq⟩ := (compatible_scale_iff x y w).mp hw
  rw [pull_frame, pull_frame]
  apply (compatible_scale_iff (x.pull f) (y.pull f) (w.pull f)).mpr
  exact ⟨q, (congrArg (image f) hq).trans (image_scale f x y q)⟩

/-- All compatible changes, including the automorphisms of a fixed datum. -/
abbrev Changes (c d : Cocycle R S) := {w : Frame S (1 : R) // ChangeSquare c.arrow d.arrow w}

/-- Full faithfulness on changes of frame, with forward map given by actual pullback. -/
def changeEquiv [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R S]
    (f : S →ₐ[R] T) (c d : Cocycle R S) : Changes c d ≃ Changes (pull f c) (pull f d) := by
  refine Equiv.ofBijective (fun w ↦ ⟨w.val.pull f, pull_change f c d _ w.property⟩) ?_
  apply (Function.bijective_iff_existsUnique _).mpr
  intro v
  obtain ⟨w, ⟨hw, hv⟩, huniq⟩ := pull_change_unique f c d v.val v.property
  exact ⟨⟨w, hw⟩, Subtype.ext hv, fun w' hw' ↦
    Subtype.ext (huniq w'.val ⟨w'.property, congrArg Subtype.val hw'⟩)⟩

end Changes

/-! ## Common refinements -/

/-- An affine finite étale cover of the dyadic base, with no choice of roots. -/
structure Cover where
  A : Type
  [ring : CommRing A]
  [alg : Algebra DyadicInt A]
  [finite : Module.Finite DyadicInt A]
  [etale : Algebra.Etale DyadicInt A]
  [faithful : Module.FaithfullyFlat DyadicInt A]

attribute [instance] Cover.ring Cover.alg Cover.finite Cover.etale Cover.faithful

theorem Cover.spec (S : Cover) : FiniteEtaleCover DyadicInt S.A :=
  finiteEtaleCover_of_algebra S.finite S.etale S.faithful

/-- The chart used for the original enumeration. -/
def standard : Cover where
  A := Splitting
  finite := splitting_algebra.1
  etale := splitting_algebra.2.1
  faithful := splitting_algebra.2.2

/-- Fibre products give common refinements of any two covers. -/
def common (S T : Cover) : Cover where
  A := S.A ⊗[DyadicInt] T.A
  finite := Module.Finite.trans S.A _
  etale := Algebra.Etale.comp _ S.A _
  faithful := Module.FaithfullyFlat.trans _ S.A _

/-- The two structure maps to the common refinement. -/
def left (S T : Cover) : S.A →ₐ[DyadicInt] (common S T).A :=
  Algebra.TensorProduct.includeLeft (R := DyadicInt) (B := T.A)

def right (S T : Cover) : T.A →ₐ[DyadicInt] (common S T).A :=
  Algebra.TensorProduct.includeRight (R := DyadicInt) (A := S.A)

section Comparison

variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
  [Algebra DyadicInt S] [Algebra DyadicInt T] [Algebra DyadicInt U]
  [Module.Finite DyadicInt S] [Module.FaithfullyFlat DyadicInt S]
  [Module.Finite DyadicInt T] [Module.FaithfullyFlat DyadicInt T]
  [Module.FaithfullyFlat DyadicInt U]

theorem realize (c : Cocycle DyadicInt S) :
    ∃ a : DyadicIntˣ, ∃ x : Frame S (a : DyadicInt), c = x.cocycle := by
  let := dyadicSubalgebra_pid
  exact effective c

/-- Recover a square class directly from the cocycle on its own cover. -/
def invariant (c : Cocycle DyadicInt S) : UnitSquareClasses :=
  ((realize c).choose : UnitSquareClasses)

private theorem kummer_eq (a b : DyadicIntˣ) :
    KummerIso (a : DyadicInt) b ↔ (a : UnitSquareClasses) = (b : UnitSquareClasses) := by
  rw [kummerIso_iff_unit, unitSquareClasses_eq_iff]
  apply exists_congr
  intro w
  rw [← Subtype.val_inj, Subalgebra.coe_mul, Subalgebra.coe_pow]

theorem iso_iff (c d : Cocycle DyadicInt S) : c.IsIso d ↔ invariant c = invariant d := by
  obtain ⟨x, hx⟩ := (realize c).choose_spec
  obtain ⟨y, hy⟩ := (realize d).choose_spec
  exact (Cocycle.isIso_iff (x := x) (y := y) (congrArg Cocycle.arrow hx)
    (congrArg Cocycle.arrow hy)).trans (kummer_eq _ _)

theorem invariant_frame (a : DyadicIntˣ) (x : Frame S (a : DyadicInt)) :
    invariant x.cocycle = (a : UnitSquareClasses) := by
  obtain ⟨y, hy⟩ := (realize x.cocycle).choose_spec
  apply (kummer_eq _ _).mp
  exact (Cocycle.isIso_iff (x := y) (y := x) (congrArg Cocycle.arrow hy) rfl).mp
    ((iso_iff x.cocycle x.cocycle).mpr rfl)

theorem invariant_pull (f : S →ₐ[DyadicInt] T) (c : Cocycle DyadicInt S) :
    invariant (pull f c) = invariant c := by
  obtain ⟨a, x, rfl⟩ := realize c
  rw [pull_frame, invariant_frame a, invariant_frame a]

/-- The comparison is independent of both maps to the common refinement.
The target only has to be faithfully flat over the base. -/
theorem common_iff (f : S →ₐ[DyadicInt] U) (g : T →ₐ[DyadicInt] U)
    (c : Cocycle DyadicInt S) (d : Cocycle DyadicInt T) :
    (pull f c).IsIso (pull g d) ↔ invariant c = invariant d := by
  obtain ⟨a, x, rfl⟩ := realize c
  obtain ⟨b, y, rfl⟩ := realize d
  rw [kummer_common_iff, invariant_frame a, invariant_frame b, kummer_eq]

/-- Even distinct maps out of the same cover neither merge nor separate classes. -/
theorem pull_iso_iff (f g : S →ₐ[DyadicInt] U) (c d : Cocycle DyadicInt S) :
    (pull f c).IsIso (pull g d) ↔ c.IsIso d :=
  (common_iff f g c d).trans (iso_iff c d).symm

/-- On every finite faithfully flat refinement of the standard chart, all
cocycles are reached up to isomorphism, by the actual pullback map. -/
theorem pull_essentially_surjective (f : Splitting →ₐ[DyadicInt] S) (c : Cocycle DyadicInt S) :
    ∃ a : DyadicIntˣ, (pull f (integralFrame a).cocycle).IsIso c := by
  obtain ⟨a, x, rfl⟩ := realize c
  refine ⟨a, (iso_iff _ _).mpr ?_⟩
  rw [pull_frame, invariant_frame a, invariant_frame a]

end Comparison
/-! ## The twelve entries on any refinement of the standard cover -/

abbrev Point := LegendreRing →ₐ[DyadicInt] DyadicInt
abbrev Pair (S : Type) [CommRing S] [Algebra DyadicInt S] := Point × Cocycle DyadicInt S

section Refined

variable {S : Type} [CommRing S] [Algebra DyadicInt S]

def PairIso (X Y : Pair S) : Prop := X.1 = Y.1 ∧ X.2.IsIso Y.2

def refinePair (f : Splitting →ₐ[DyadicInt] S) (X : AtlasPair) : Pair S :=
  (X.1, pull f X.2)

variable [Module.FaithfullyFlat DyadicInt S]

theorem refinePair_iff (f g : Splitting →ₐ[DyadicInt] S) (X Y : AtlasPair) :
    PairIso (refinePair f X) (refinePair g Y) ↔ AtlasIso X Y := by
  let := splitting_algebra.1
  let := splitting_algebra.2.2
  exact and_congr_right' (pull_iso_iff f g X.2 Y.2)

/-- Two rows tested with independently chosen refinements are isomorphic
exactly when their list entries are equal. No finiteness of `S` is needed. -/
theorem listed_common_iff (f g : Splitting →ₐ[DyadicInt] S) (p q : AffineEntry) :
    PairIso (refinePair f (listedAtlasPair p)) (refinePair g (listedAtlasPair q)) ↔ p = q := by
  rw [refinePair_iff, ← atlasClassOf_eq_iff]
  exact listedAtlasClass_bijective.injective.eq_iff

variable [Module.Finite DyadicInt S]

def pairSetoid (S : Type) [CommRing S] [Algebra DyadicInt S]
    [Module.FaithfullyFlat DyadicInt S] [Module.Finite DyadicInt S] : Setoid (Pair S) where
  r := PairIso
  iseqv := by
    have h (X Y : Pair S) : PairIso X Y ↔ (X.1, invariant X.2) = (Y.1, invariant Y.2) := by
      rw [PairIso, Prod.mk.injEq, iso_iff]
    exact ⟨fun X ↦ (h X X).mpr rfl, fun {X Y} e ↦ (h Y X).mpr ((h X Y).mp e).symm,
      fun {X Y Z} e e' ↦ (h X Z).mpr (((h X Y).mp e).trans ((h Y Z).mp e'))⟩

abbrev PairClasses (S : Type) [CommRing S] [Algebra DyadicInt S]
    [Module.FaithfullyFlat DyadicInt S] [Module.Finite DyadicInt S] := Quotient (pairSetoid S)

def pairClass (X : Pair S) : PairClasses S := Quotient.mk (pairSetoid S) X

theorem pairClass_iff (X Y : Pair S) : pairClass X = pairClass Y ↔ PairIso X Y :=
  @Quotient.eq _ (pairSetoid S) X Y

/-- The induced equivalence is literally pullback on representatives. -/
def refinementEquiv (f : Splitting →ₐ[DyadicInt] S) : AtlasClasses ≃ PairClasses S := by
  let F : AtlasPair → PairClasses S := fun X ↦ pairClass (refinePair f X)
  have h (X Y : AtlasPair) : F X = F Y ↔ AtlasIso X Y :=
    (pairClass_iff _ _).trans (refinePair_iff _ _ _ _)
  refine Equiv.ofBijective (Quotient.lift F (fun X Y e ↦ (h X Y).mpr e)) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun X Y e ↦ (atlasClassOf_eq_iff X Y).mpr ((h X Y).mp e)
  · intro y
    refine Quotient.inductionOn y ?_
    intro Y
    obtain ⟨a, ha⟩ := pull_essentially_surjective f Y.2
    exact ⟨atlasClassOf (Y.1, (integralFrame a).cocycle), (pairClass_iff _ Y).mpr ⟨rfl, ha⟩⟩

theorem refinementEquiv_apply (f : Splitting →ₐ[DyadicInt] S) (X : AtlasPair) :
    refinementEquiv f (atlasClassOf X) = pairClass (refinePair f X) := rfl

theorem refinementEquiv_independent (f g : Splitting →ₐ[DyadicInt] S) :
    refinementEquiv f = refinementEquiv g := by
  ext x
  refine Quotient.inductionOn x ?_
  intro X
  rw [show Quotient.mk _ X = atlasClassOf X from rfl, refinementEquiv_apply, refinementEquiv_apply,
    pairClass_iff, refinePair_iff, ← atlasClassOf_eq_iff]

def listed (f : Splitting →ₐ[DyadicInt] S) (p : AffineEntry) : PairClasses S :=
  pairClass (refinePair f (listedAtlasPair p))

theorem listed_bijective (f : Splitting →ₐ[DyadicInt] S) : Function.Bijective (listed f) :=
  (refinementEquiv f).bijective.comp listedAtlasClass_bijective

theorem refined_exactly_once (f : Splitting →ₐ[DyadicInt] S) (X : Pair S) :
    ∃! p : AffineEntry, PairIso (refinePair f (listedAtlasPair p)) X :=
  (existsUnique_congr fun p ↦ pairClass_iff (refinePair f (listedAtlasPair p)) X).mp
    (((Function.bijective_iff_existsUnique _).mp (listed_bijective f)) (pairClass X))

/-- The twelve refined classes match the eligible rational affine pairs row by row. -/
def refinedAffineEquiv (f : Splitting →ₐ[DyadicInt] S) : PairClasses S ≃ AffineClasses :=
  (refinementEquiv f).symm.trans atlasAffineEquiv

theorem refinedAffineEquiv_listed (f : Splitting →ₐ[DyadicInt] S) (p : AffineEntry) :
    refinedAffineEquiv f (listed f p) = listedAffineClass p := by
  change atlasAffineEquiv ((refinementEquiv f).symm
    (refinementEquiv f (listedAtlasClass p))) = _
  rw [Equiv.symm_apply_apply, atlasAffineEquiv_listed]

theorem twelve_refinement (f : Splitting →ₐ[DyadicInt] S) :
    Nat.card (PairClasses S) = 12 ∧ Function.Bijective (listed f) ∧
    (∀ p, refinedAffineEquiv f (listed f p) = listedAffineClass p) ∧
    (∀ X : Pair S, ∃! p : AffineEntry, PairIso (refinePair f (listedAtlasPair p)) X) ∧
    ∀ (g : Splitting →ₐ[DyadicInt] S) (p q : AffineEntry), listed f p = listed g q ↔ p = q := by
  refine ⟨(Nat.card_congr (refinedAffineEquiv f)).trans affineClasses_card,
    listed_bijective f, refinedAffineEquiv_listed f, refined_exactly_once f, ?_⟩
  exact fun g p q ↦ (pairClass_iff _ _).trans (listed_common_iff f g p q)

end Refined
/-! ## Varying the finite étale cover -/

/-- The cover is part of the presentation. It need not refine the standard one. -/
structure Presentation where
  cover : Cover
  pair : Pair cover.A

/-- Compare the scheme descent arrows on a specified common refinement. -/
def Agree (X Y : Presentation) {U : Cover} (f : X.cover.A →ₐ[DyadicInt] U.A)
    (g : Y.cover.A →ₐ[DyadicInt] U.A) : Prop :=
  X.pair.1 = Y.pair.1 ∧ (pull f X.pair.2).IsIso (pull g Y.pair.2)

/-- Existence of a comparison, without any specified common refinement. -/
def Same (X Y : Presentation) : Prop :=
  ∃ (U : Cover) (f : X.cover.A →ₐ[DyadicInt] U.A) (g : Y.cover.A →ₐ[DyadicInt] U.A), Agree X Y f g

def value (X : Presentation) : IntegralClasses := (X.pair.1, invariant X.pair.2)

theorem agree_iff (X Y : Presentation) {U : Cover} (f : X.cover.A →ₐ[DyadicInt] U.A)
    (g : Y.cover.A →ₐ[DyadicInt] U.A) : Agree X Y f g ↔ value X = value Y := by
  rw [Agree, value, value, Prod.mk.injEq, common_iff]

theorem same_iff (X Y : Presentation) : Same X Y ↔ value X = value Y := by
  constructor
  · rintro ⟨U, f, g, h⟩
    exact (agree_iff X Y f g).mp h
  · intro h
    exact ⟨common X.cover Y.cover, left _ _, right _ _, (agree_iff X Y _ _).mpr h⟩

/-- Comparison on one common refinement is equivalent to comparison on any other. -/
theorem same_iff_agree (X Y : Presentation) {U : Cover} (f : X.cover.A →ₐ[DyadicInt] U.A)
    (g : Y.cover.A →ₐ[DyadicInt] U.A) : Same X Y ↔ Agree X Y f g :=
  (same_iff X Y).trans (agree_iff X Y f g).symm

def presentationSetoid : Setoid Presentation where
  r := Same
  iseqv := ⟨fun X ↦ (same_iff X X).mpr rfl,
    fun {X Y} h ↦ (same_iff Y X).mpr ((same_iff X Y).mp h).symm,
    fun {X Y Z} h k ↦ (same_iff X Z).mpr (((same_iff X Y).mp h).trans ((same_iff Y Z).mp k))⟩

abbrev PresentationClasses := Quotient presentationSetoid

def classOf (X : Presentation) : PresentationClasses := Quotient.mk presentationSetoid X

theorem classOf_iff (X Y : Presentation) : classOf X = classOf Y ↔ Same X Y :=
  @Quotient.eq _ presentationSetoid X Y

def present (X : AtlasPair) : Presentation := ⟨standard, X⟩

theorem same_present_iff (X Y : AtlasPair) : Same (present X) (present Y) ↔ AtlasIso X Y := by
  let i := AlgHom.id DyadicInt standard.A
  exact (same_iff_agree (U := standard) (present X) (present Y) i i).trans
    (refinePair_iff (S := standard.A) i i X Y)

/-- Every presentation is compared with the list on the tensor product of its
own cover and the standard one. The same row works on every common refinement. -/
theorem presentations_exactly_once (X : Presentation) :
    ∃! p : AffineEntry, Same (present (listedAtlasPair p)) X := by
  let U := common standard X.cover
  let f : Splitting →ₐ[DyadicInt] U.A := left standard X.cover
  let g : X.cover.A →ₐ[DyadicInt] U.A := right standard X.cover
  refine (existsUnique_congr fun p ↦ (same_iff_agree (U := U) (present (listedAtlasPair p))
    X f g).symm).mp ?_
  exact refined_exactly_once f (X.pair.1, pull g X.pair.2)

/-- Forgetting the choice of the original cover gives an equivalence on classes. -/
def presentationsEquiv : AtlasClasses ≃ PresentationClasses := by
  let F : AtlasPair → PresentationClasses := fun X ↦ classOf (present X)
  have h (X Y : AtlasPair) : F X = F Y ↔ AtlasIso X Y :=
    (classOf_iff _ _).trans (same_present_iff X Y)
  refine Equiv.ofBijective (Quotient.lift F (fun X Y e ↦ (h X Y).mpr e)) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun X Y e ↦ (atlasClassOf_eq_iff X Y).mpr ((h X Y).mp e)
  · intro y
    refine Quotient.inductionOn y ?_
    intro Y
    obtain ⟨p, hp, _⟩ := presentations_exactly_once Y
    exact ⟨listedAtlasClass p, (classOf_iff _ Y).mpr hp⟩

def listedPresentation (p : AffineEntry) := classOf (present (listedAtlasPair p))

def presentationsAffineEquiv : PresentationClasses ≃ AffineClasses :=
  presentationsEquiv.symm.trans atlasAffineEquiv

/-- The quotient by isomorphism on a common refinement, allowing all affine
finite étale faithfully flat presentations, still gives the original twelve rows. -/
theorem twelve_presentations :
    Nat.card PresentationClasses = 12 ∧ Function.Bijective listedPresentation ∧
    (∀ p, presentationsAffineEquiv (listedPresentation p) = listedAffineClass p) ∧
    ∀ X : Presentation, ∃! p : AffineEntry, Same (present (listedAtlasPair p)) X := by
  refine ⟨(Nat.card_congr presentationsAffineEquiv).trans affineClasses_card,
    presentationsEquiv.bijective.comp listedAtlasClass_bijective, ?_, presentations_exactly_once⟩
  intro p
  change atlasAffineEquiv (presentationsEquiv.symm (presentationsEquiv (listedAtlasClass p))) = _
  rw [Equiv.symm_apply_apply, atlasAffineEquiv_listed]

end

end Q478.Twelve.TorsorRefinement
