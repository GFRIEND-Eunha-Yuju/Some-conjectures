import TorsorDescent
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Cover.Sigma
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Example 5.2 on varying étale scheme covers

The Legendre point is given locally by a morphism on the cover equalizing
the two projections. Effective epimorphy descends it uniquely to the base.
The transition is a scheme morphism `X ×[B] X ⟶ μ₂` over the dyadic base `B`.
We read it on affine refinements and compare the resulting diagrams by actual
changes of frame. An étale surjection onto the base admits such a refinement
by compactness of the base and openness of étale morphisms.
-/

noncomputable section

namespace Q478.Twelve.TwelveDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits QuadraticAlgebra
open TorsorAtlas KummerCover
open TorsorRefinement (pull)
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

local notation "R" => DyadicInt
abbrev Base := Spec (.of R)
abbrev Mu := Spec (.of (KummerAlg (1 : R)))

variable {X Y : Scheme.{0}} {f : X ⟶ Base} {g : Y ⟶ Base}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- An algebra-valued point of the covering scheme over the dyadic base. -/
abbrev Test (f : X ⟶ Base) (A : Type) [CommRing A] [Algebra R A] :=
  {x : Spec (.of A) ⟶ X // x ≫ f = projection R A}

def spec (i : A →ₐ[R] B) := Spec.map (CommRingCat.ofHom i.toRingHom)

theorem spec_over (i : A →ₐ[R] B) : spec i ≫ projection R A = projection R B := by
  have h : i.toRingHom.comp (algebraMap R A) = algebraMap R B := RingHom.ext i.commutes
  rw [spec, projection, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem spec_comp (i : A →ₐ[R] B) (j : B →ₐ[R] C) : spec j ≫ spec i = spec (j.comp i) := by
  rw [spec, spec, ← Spec.map_comp]
  rfl

def pre (x : Test f A) (i : A →ₐ[R] B) : Test f B :=
  ⟨spec i ≫ x.val, by rw [Category.assoc, x.property, spec_over]⟩

theorem pre_comp (x : Test f A) (i : A →ₐ[R] B) (j : B →ₐ[R] C) :
    pre (pre x i) j = pre x (j.comp i) := by
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.val) (spec_comp i j))

/-- Evaluation of the coordinate `z` of `μ₂` on the double overlap. -/
def pair (x y : Test f A) : Spec (.of A) ⟶ pullback f f :=
  pullback.lift x.val y.val (x.property.trans y.property.symm)

def val (d : pullback f f ⟶ Mu) (x y : Test f A) : A :=
  (Spec.preimage (pair x y ≫ d)).hom (ω : KummerAlg (1 : R))

theorem val_sq (d : pullback f f ⟶ Mu) (x y : Test f A) : val d x y ^ 2 = 1 := by
  rw [val, ← map_pow, kummer_omega_sq, map_one, map_one]

theorem val_pre (d : pullback f f ⟶ Mu) (x y : Test f A) (i : A →ₐ[R] B) :
    val d (pre x i) (pre y i) = i (val d x y) := by
  have h : pair (pre x i) (pre y i) = spec i ≫ pair x y := by
    apply pullback.hom_ext <;> simp [pair, pre]
  rw [val, h, Category.assoc, Spec.preimage_comp, spec, Spec.preimage_map]
  rfl

/-- The cocycle law is tested on triples of affine points, including every
chart of the triple fibre product. The arrow itself is a morphism over `Base`. -/
structure Datum (f : X ⟶ Base) where
  arrow : pullback f f ⟶ Mu
  over_base : arrow ≫ projection R (KummerAlg (1 : R)) = pullback.fst f f ≫ f
  law : ∀ (A : Type) [CommRing A] [Algebra R A] (x y z : Test f A),
    val arrow x y * val arrow y z = val arrow x z

/-- Read the transition as an invertible section with square one. -/
def Datum.frame (d : Datum f) (x y : Test f A) : Frame A (1 : R) :=
  let h := val_sq d.arrow x y
  let u : Aˣ := ⟨val d.arrow x y, val d.arrow x y, by rw [← sq, h], by rw [← sq, h]⟩
  ⟨u, h.trans (map_one _).symm⟩

/-- Restriction of a geometric datum along a genuine affine point. -/
def Datum.read (d : Datum f) (x : Test f A) : Cocycle R A where
  arrow := d.frame (pre x Algebra.TensorProduct.includeLeft)
    (pre x Algebra.TensorProduct.includeRight)
  law T _ _ i j k := by
    have h (u v : A →ₐ[R] T) : pairMap u v
        (val d.arrow (pre x Algebra.TensorProduct.includeLeft)
          (pre x Algebra.TensorProduct.includeRight)) = val d.arrow (pre x u) (pre x v) := by
      rw [← val_pre, pre_comp, pre_comp, pairMap, Algebra.TensorProduct.lift_comp_includeLeft,
        Algebra.TensorProduct.lift_comp_includeRight']
    exact (congrArg₂ (· * ·) (h i j) (h j k)).trans
      ((d.law T _ _ _).trans (h i k).symm)

/-- Every surjective étale scheme cover has an affine étale refinement over
`Base`. The map from the refinement to `X` need not itself be surjective. -/
theorem affine_refinement (f : X ⟶ Base) [Etale f] [Surjective f] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Test f A),
      Etale (projection R A) ∧ Surjective (projection R A) := by
  let U : Scheme.Cover.{0} (Scheme.precoverage @Etale) Base := f.cover inferInstance
  let : QuasiCompactCover U.toPreZeroHypercover :=
    .of_isOpenMap (𝒰 := U) (fun _ ↦ f.isOpenMap)
  obtain ⟨V, r, hfin, _⟩ := QuasiCompactCover.exists_hom.{0,0} U
  have : Finite V.cover.I₀ := hfin
  have (j : V.cover.I₀) : IsAffine (V.cover.X j) := inferInstanceAs (IsAffine (Spec (V.X j)))
  let Z := ∐ V.cover.X
  have : IsAffine Z := by unfold Z; infer_instance
  let p : Z ⟶ X := Sigma.desc (fun j ↦ r.h₀ j)
  have hp : p ≫ f = Sigma.desc V.cover.f := by
    apply Sigma.hom_ext
    intro j
    unfold p
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact r.w₀ j
  let q := Z.isoSpec.inv ≫ p
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (q ≫ f)
  let := φ.hom.toAlgebra
  refine ⟨_, _, _, ⟨q, hφ.symm⟩, ?_⟩
  change Etale (Spec.map φ) ∧ Surjective (Spec.map φ)
  rw [hφ, show q ≫ f = Z.isoSpec.inv ≫ Sigma.desc V.cover.f by unfold q; rw [Category.assoc, hp]]
  have : Etale (Sigma.desc V.cover.f) := IsZariskiLocalAtSource.sigmaDesc V.cover.map_prop
  exact ⟨inferInstance, inferInstance⟩

/-! ## From the affine cocycle to a morphism of schemes -/

def asTest (i : A →ₐ[R] B) : Test (projection R A) B := ⟨spec i, spec_over i⟩

theorem test_surjective : Function.Surjective (asTest (A := A) (B := B)) := by
  intro x
  exact ⟨Spec.homEquivAlgHom x, Spec.homEquivAlgHom.symm_apply_apply x⟩

private theorem pair_spec (i j : A →ₐ[R] B) :
    pair (asTest i) (asTest j) ≫ (pullbackSpecIso R A A).hom = spec (pairMap i j) := by
  rw [← cancel_mono (pullbackSpecIso R A A).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [pair, pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst]
    change spec i = spec (pairMap i j) ≫ spec (Algebra.TensorProduct.includeLeft (S := R))
    rw [spec_comp, pairMap, Algebra.TensorProduct.lift_comp_includeLeft]
  · rw [pair, pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd]
    change spec j = spec (pairMap i j) ≫ spec Algebra.TensorProduct.includeRight
    rw [spec_comp, pairMap, Algebra.TensorProduct.lift_comp_includeRight']

private def evaluate (w : Frame A (1 : R)) : KummerAlg (1 : R) →ₐ[R] A :=
  QuadraticAlgebra.lift ⟨w.unit, by rw [← sq, w.sq, zero_smul, add_zero,
    Algebra.algebraMap_eq_smul_one]⟩

/-- The map to `μ₂` in affine coordinates sends its generator to the transition unit. -/
def affineArrow (c : Cocycle R A) : pullback (projection R A) (projection R A) ⟶ Mu :=
  (pullbackSpecIso R A A).hom ≫ spec (evaluate c.arrow)

theorem val_affineArrow (c : Cocycle R A) (i j : A →ₐ[R] B) :
    val (affineArrow c) (asTest i) (asTest j) = pairMap i j c.arrow.unit := by
  rw [val, affineArrow, ← Category.assoc, pair_spec, spec_comp, spec, Spec.preimage_map]
  change pairMap i j (evaluate c.arrow ω) = _
  simp [evaluate]

def affineDatum (c : Cocycle R A) : Datum (projection R A) where
  arrow := affineArrow c
  over_base := by
    rw [affineArrow, Category.assoc, spec_over]
    let i : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeLeft
    rw [← spec_over i, ← Category.assoc]
    exact congrArg (· ≫ projection R A) (pullbackSpecIso_hom_fst R A A)
  law T _ _ x y z := by
    obtain ⟨i, rfl⟩ := test_surjective x
    obtain ⟨j, rfl⟩ := test_surjective y
    obtain ⟨k, rfl⟩ := test_surjective z
    rw [val_affineArrow, val_affineArrow, val_affineArrow]
    exact c.law T i j k

/-- Reading the geometric arrow along any algebra map gives literal ring pullback. -/
theorem read_affine (c : Cocycle R A) (i : A →ₐ[R] B) :
    (affineDatum c).read (asTest i) = pull i c := by
  apply Cocycle.ext
  apply Frame.ext
  apply Units.ext
  let l : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeRight
  have h (j : B →ₐ[R] B ⊗[R] B) : pre (asTest i) j = asTest (j.comp i) :=
    Subtype.ext (spec_comp i j)
  change val (affineArrow c) (pre (asTest i) l) (pre (asTest i) r) = _
  rw [h, h, val_affineArrow]
  rfl

/-! ## Independence of affine refinements -/

theorem Datum.read_pre (d : Datum f) (x : Test f A) (i : A →ₐ[R] B) :
    d.read (pre x i) = pull i (d.read x) := by
  apply Cocycle.ext
  apply Frame.ext
  apply Units.ext
  let l : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeRight
  change val d.arrow (pre (pre x i) l) (pre (pre x i) r) =
    pairMap (l.comp i) (r.comp i) (val d.arrow (pre x Algebra.TensorProduct.includeLeft)
      (pre x Algebra.TensorProduct.includeRight))
  rw [← val_pre, pre_comp, pre_comp, pre_comp, pre_comp, pairMap,
    Algebra.TensorProduct.lift_comp_includeLeft, Algebra.TensorProduct.lift_comp_includeRight']

section Faithful

variable [Module.FaithfullyFlat R A]

/-- The actual frame change between two arbitrary lifts to the same scheme is
`d(x,y)`. Its commuting square follows from the cocycle law twice. -/
theorem Datum.change (d : Datum f) (x y : Test f A) :
    ChangeSquare (d.read x).arrow (d.read y).arrow (d.frame x y) := by
  obtain ⟨a, u, _, _, hu, _⟩ := TorsorDescent.dyadic_descent (d.read x)
  obtain ⟨b, v, _, _, hv, _⟩ := TorsorDescent.dyadic_descent (d.read y)
  rw [hu, hv]
  apply (compatible_iff u v (d.frame x y)).mpr
  let l : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeLeft
  let r : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeRight
  change u.cocycle.arrow.unit = v.cocycle.arrow.unit *
    (image l (d.frame x y).unit / image r (d.frame x y).unit)
  rw [← hu, ← hv, ← mul_div_assoc, eq_div_iff_mul_eq', mul_comm (d.read y).arrow.unit]
  apply Units.ext
  change val d.arrow (pre x l) (pre x r) * r (val d.arrow x y) =
    l (val d.arrow x y) * val d.arrow (pre y l) (pre y r)
  rw [← val_pre, ← val_pre, d.law, d.law]

private theorem realize (c : Cocycle R A) : ∃ a : Rˣ, ∃ u : Frame A (a : R), c = u.cocycle := by
  obtain ⟨a, u, _, _, hu, _⟩ := TorsorDescent.dyadic_descent c
  exact ⟨a, u, hu⟩

def invariant (c : Cocycle R A) : UnitSquareClasses := ((realize c).choose : UnitSquareClasses)

private theorem kummer_eq (a b : Rˣ) :
    KummerIso (a : R) b ↔ (a : UnitSquareClasses) = (b : UnitSquareClasses) := by
  rw [kummerIso_iff_unit, unitSquareClasses_eq_iff]
  apply exists_congr
  intro w
  rw [← Subtype.val_inj, Subalgebra.coe_mul, Subalgebra.coe_pow]

theorem iso_iff (c e : Cocycle R A) : c.IsIso e ↔ invariant c = invariant e := by
  obtain ⟨x, hx⟩ := (realize c).choose_spec
  obtain ⟨y, hy⟩ := (realize e).choose_spec
  exact (Cocycle.isIso_iff (x := x) (y := y) (congrArg Cocycle.arrow hx)
    (congrArg Cocycle.arrow hy)).trans (kummer_eq _ _)

theorem invariant_frame (a : Rˣ) (x : Frame A (a : R)) :
    invariant x.cocycle = (a : UnitSquareClasses) := by
  obtain ⟨y, hy⟩ := (realize x.cocycle).choose_spec
  apply (kummer_eq _ _).mp
  exact (Cocycle.isIso_iff (x := y) (y := x) (congrArg Cocycle.arrow hy) rfl).mp
    ((iso_iff x.cocycle x.cocycle).mpr rfl)

variable [Module.FaithfullyFlat R B]

theorem invariant_pull (i : A →ₐ[R] B) (c : Cocycle R A) : invariant (pull i c) = invariant c := by
  obtain ⟨a, x, rfl⟩ := realize c
  rw [TorsorRefinement.pull_frame, invariant_frame a, invariant_frame a]

/-- Two independently chosen affine refinements give the same square class. -/
theorem Datum.independent (d : Datum f) (x : Test f A) (y : Test f B) :
    invariant (d.read x) = invariant (d.read y) := by
  let : Module.FaithfullyFlat R (A ⊗[R] B) := Module.FaithfullyFlat.trans _ A _
  let i : A →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
  rw [← invariant_pull i, ← invariant_pull j (d.read y), ← Datum.read_pre, ← Datum.read_pre]
  exact (iso_iff _ _).mp ⟨_, d.change _ _⟩

end Faithful

/-! ## Comparison on a common refinement of two scheme covers -/

theorem faithfullyFlat (A : Type) [CommRing A] [Algebra R A] (he : Etale (projection R A))
    (hs : Surjective (projection R A)) : Module.FaithfullyFlat R A := by
  apply RingHom.faithfullyFlat_algebraMap_iff.mp
  exact (flat_and_surjective_SpecMap_iff _).mp ⟨inferInstance, hs⟩

abbrev Line := Spec (.of LegendreRing)

private theorem spec_injective : Function.Injective (spec (A := A) (B := B)) := by
  intro i j h
  exact Spec.homEquivAlgHom.symm.injective (show asTest i = asTest j from Subtype.ext h)

private theorem projection_self : projection R R = 𝟙 Base := Spec.map_id _

/-- Local Legendre morphism and transition on a varying scheme cover. -/
structure Presentation where
  X : Scheme.{0}
  f : X ⟶ Base
  [etale : Etale f]
  [surj : Surjective f]
  chart : X ⟶ Line
  chart_base : chart ≫ projection R LegendreRing = f
  chart_overlap : pullback.fst f f ≫ chart = pullback.snd f f ≫ chart
  datum : Datum f

attribute [instance] Presentation.etale Presentation.surj

/-- An étale surjection is an effective epimorphism. The local map to the
Legendre chart therefore recovers one and only one integral algebra point. -/
theorem Presentation.descend (P : Presentation) :
    ∃! p : TorsorRefinement.Point, P.f ≫ spec p = P.chart := by
  obtain ⟨u, hu⟩ := IsRegularEpi.exists_of_isKernelPair P.f (IsKernelPair.of_hasPullback _)
    P.chart P.chart_overlap
  have h : u ≫ projection R LegendreRing = projection R R := by
    rw [projection_self, ← cancel_epi P.f, ← Category.assoc, hu, P.chart_base, Category.comp_id]
  obtain ⟨p, hp⟩ := test_surjective (⟨u, h⟩ : Test (projection R LegendreRing) R)
  have ep : spec p = u := congrArg Subtype.val hp
  refine ⟨p, (congrArg (P.f ≫ ·) ep).trans hu, ?_⟩
  intro q hq
  apply spec_injective
  rw [ep, ← cancel_epi P.f, hq, hu]

def Presentation.point (P : Presentation) : TorsorRefinement.Point := P.descend.choose

theorem Presentation.point_spec (P : Presentation) : P.f ≫ spec P.point = P.chart :=
  P.descend.choose_spec.1

theorem chart_eq_iff (P Q : Presentation) [Module.FaithfullyFlat R A]
    (x : Test P.f A) (y : Test Q.f A) :
    x.val ≫ P.chart = y.val ≫ Q.chart ↔ P.point = Q.point := by
  have ff : (algebraMap R A).FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨hf, hs⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R A))).mpr ff
  have : Flat (projection R A) := hf
  have : Surjective (projection R A) := hs
  rw [← P.point_spec, ← Q.point_spec, ← Category.assoc, ← Category.assoc, x.property, y.property,
    cancel_epi, spec_injective.eq_iff]

/-- On the common affine refinement compare the two local maps to the line
and the square of scheme trivializations on the double overlap. -/
def Agree (P Q : Presentation) (x : Test P.f A) (y : Test Q.f A) : Prop :=
  x.val ≫ P.chart = y.val ≫ Q.chart ∧ (P.datum.read x).IsIso (Q.datum.read y)

/-- Only one common étale refinement and one commuting change of frame are requested. -/
def Same (P Q : Presentation) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A),
    Etale (projection R A) ∧ Surjective (projection R A) ∧
    ∃ (x : Test P.f A) (y : Test Q.f A), Agree P Q x y

/-- Compactness is used over the base of the fibre product, so neither original
cover is required to be quasi-compact. -/
theorem common (P Q : Presentation) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Test P.f A) (_ : Test Q.f A),
      Etale (projection R A) ∧ Surjective (projection R A) := by
  obtain ⟨A, _, _, x, he, hs⟩ := affine_refinement (pullback.fst P.f Q.f ≫ P.f)
  refine ⟨A, _, _, ⟨x.val ≫ pullback.fst _ _, ?_⟩, ⟨x.val ≫ pullback.snd _ _, ?_⟩, he, hs⟩
  · rw [Category.assoc, x.property]
  · rw [Category.assoc, ← pullback.condition, x.property]

private theorem value_exists (P : Presentation) :
    ∃ v : UnitSquareClasses, ∀ (A : Type) [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A]
      (x : Test P.f A), invariant (P.datum.read x) = v := by
  obtain ⟨A, _, _, x, he, hs⟩ := affine_refinement P.f
  let := faithfullyFlat A he hs
  exact ⟨invariant (P.datum.read x), fun _ _ _ _ y ↦ P.datum.independent y x⟩

def value (P : Presentation) : IntegralClasses := (P.point, (value_exists P).choose)

theorem value_eq (P : Presentation) [Module.FaithfullyFlat R A] (x : Test P.f A) :
    value P = (P.point, invariant (P.datum.read x)) :=
  Prod.ext rfl ((value_exists P).choose_spec A x).symm

theorem agree_iff (P Q : Presentation) [Module.FaithfullyFlat R A]
    (x : Test P.f A) (y : Test Q.f A) : Agree P Q x y ↔ value P = value Q := by
  rw [value_eq P x, value_eq Q y, Prod.mk.injEq, Agree, chart_eq_iff, iso_iff]

theorem same_iff (P Q : Presentation) : Same P Q ↔ value P = value Q := by
  constructor
  · rintro ⟨A, _, _, he, hs, x, y, h⟩
    let := faithfullyFlat A he hs
    exact (agree_iff P Q x y).mp h
  · intro h
    obtain ⟨A, _, _, x, y, he, hs⟩ := common P Q
    let := faithfullyFlat A he hs
    exact ⟨A, _, _, he, hs, x, y, (agree_iff P Q x y).mpr h⟩

/-- A comparison on any one common faithfully flat affine test detects the
relation defined by existence of an étale comparison. -/
theorem same_iff_agree (P Q : Presentation) [Module.FaithfullyFlat R A]
    (x : Test P.f A) (y : Test Q.f A) : Same P Q ↔ Agree P Q x y :=
  (same_iff P Q).trans (agree_iff P Q x y).symm

def presentationSetoid : Setoid Presentation where
  r := Same
  iseqv := ⟨fun P ↦ (same_iff P P).mpr rfl,
    fun {P Q} h ↦ (same_iff Q P).mpr ((same_iff P Q).mp h).symm,
    fun {P Q Z} h k ↦ (same_iff P Z).mpr (((same_iff P Q).mp h).trans ((same_iff Q Z).mp k))⟩

abbrev Classes := Quotient presentationSetoid

def classOf (P : Presentation) : Classes := Quotient.mk presentationSetoid P

theorem classOf_iff (P Q : Presentation) : classOf P = classOf Q ↔ Same P Q :=
  @Quotient.eq _ presentationSetoid P Q

/-! ## Changing the covering scheme -/

def post (r : Y ⟶ X) (h : r ≫ f = g) (x : Test g A) : Test f A :=
  ⟨x.val ≫ r, by rw [Category.assoc, h, x.property]⟩

/-- The morphism of double overlaps induced by a morphism of covers. -/
def twice (r : Y ⟶ X) (h : r ≫ f = g) : pullback g g ⟶ pullback f f :=
  pullback.lift (pullback.fst g g ≫ r) (pullback.snd g g ≫ r)
    (by rw [Category.assoc, Category.assoc, h, pullback.condition])

theorem val_twice (r : Y ⟶ X) (h : r ≫ f = g) (d : Datum f) (x y : Test g A) :
    val (twice r h ≫ d.arrow) x y = val d.arrow (post r h x) (post r h y) := by
  have hp : pair x y ≫ twice r h = pair (post r h x) (post r h y) := by
    apply pullback.hom_ext <;> simp [pair, twice, post]
  rw [val, ← Category.assoc, hp]
  rfl

def Datum.refine (d : Datum f) (r : Y ⟶ X) (h : r ≫ f = g) : Datum g where
  arrow := twice r h ≫ d.arrow
  over_base := by
    rw [Category.assoc, d.over_base, twice, pullback.lift_fst_assoc, Category.assoc, h]
  law T _ _ x y z := by
    rw [val_twice, val_twice, val_twice]
    exact d.law T _ _ _

theorem Datum.read_refine (d : Datum f) (r : Y ⟶ X) (h : r ≫ f = g) (x : Test g A) :
    (d.refine r h).read x = d.read (post r h x) := by
  apply Cocycle.ext
  apply Frame.ext
  apply Units.ext
  let l : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeLeft
  let t : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeRight
  have hp (i : A →ₐ[R] A ⊗[R] A) : post r h (pre x i) = pre (post r h x) i :=
    Subtype.ext (Category.assoc _ _ _)
  change val (twice r h ≫ d.arrow) (pre x l) (pre x t) =
    val d.arrow (pre (post r h x) l) (pre (post r h x) t)
  rw [val_twice, hp, hp]

/-- On an affine pair of lifts the value on the generator determines the
whole map to the group scheme, including its map on scalars. -/
theorem Datum.pair_spec (d : Datum f) (x y : Test f A) :
    pair x y ≫ d.arrow = spec (evaluate (d.frame x y)) := by
  have h : (pair x y ≫ d.arrow) ≫ projection R (KummerAlg (1 : R)) = projection R A := by
    rw [Category.assoc, d.over_base, pair, pullback.lift_fst_assoc, x.property]
  obtain ⟨i, hi⟩ := test_surjective (⟨_, h⟩ : Test (projection R (KummerAlg (1 : R))) A)
  have e : spec i = pair x y ≫ d.arrow := congrArg Subtype.val hi
  rw [← e]
  apply congrArg spec
  apply QuadraticAlgebra.algHom_ext
  have k : evaluate (d.frame x y) ω = val d.arrow x y := by simp [evaluate, Datum.frame]
  rw [k, val, ← e, spec, Spec.preimage_map]
  rfl

/-- Reading and reconstructing a transition recovers the actual pullback on
scheme fibre products, even when the original covering scheme is non-affine. -/
theorem Datum.arrow_refine (d : Datum f) (x : Test f A) :
    twice x.val x.property ≫ d.arrow = affineArrow (d.read x) := by
  let l : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeLeft
  let r : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeRight
  have h : (pullbackSpecIso R A A).inv ≫ twice x.val x.property = pair (pre x l) (pre x r) := by
    apply pullback.hom_ext
    · rw [Category.assoc, twice, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst,
        pair, pullback.lift_fst]
      rfl
    · rw [Category.assoc, twice, pullback.lift_snd, ← Category.assoc, pullbackSpecIso_inv_snd,
        pair, pullback.lift_snd]
      rfl
  rw [← cancel_epi (pullbackSpecIso R A A).inv, ← Category.assoc, h, affineArrow,
    Iso.inv_hom_id_assoc]
  exact d.pair_spec _ _

/-- On every faithfully flat affine refinement, the two geometric arrows
are precisely the restriction of the descended point and the transition of
a Kummer equation trivialized on this very refinement. -/
theorem Presentation.effective (P : Presentation) [Module.FaithfullyFlat R A] (x : Test P.f A) :
    x.val ≫ P.chart = projection R A ≫ spec P.point ∧
    ∃ a : Rˣ, ∃ u : Frame A (a : R), FiniteEtaleCover R (KummerAlg (a : R)) ∧
      Equivariant u.chart ∧ twice x.val x.property ≫ P.datum.arrow = affineArrow u.cocycle := by
  obtain ⟨a, u, he, hq, hu, _⟩ := TorsorDescent.dyadic_descent (P.datum.read x)
  refine ⟨?_, a, u, he, hq, ?_⟩
  · rw [← P.point_spec, ← Category.assoc, x.property]
  · rw [Datum.arrow_refine, hu]

def Presentation.refine (P : Presentation) (r : Y ⟶ P.X) [Etale (r ≫ P.f)]
    [Surjective (r ≫ P.f)] : Presentation where
  X := Y
  f := r ≫ P.f
  chart := r ≫ P.chart
  chart_base := by rw [Category.assoc, P.chart_base]
  chart_overlap := by
    have h := congrArg (twice r (f := P.f) (g := r ≫ P.f) rfl ≫ ·) P.chart_overlap
    simpa only [twice, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc] using h
  datum := P.datum.refine r rfl

theorem Presentation.point_refine (P : Presentation) (r : Y ⟶ P.X) [Etale (r ≫ P.f)]
    [Surjective (r ≫ P.f)] : (P.refine r).point = P.point := by
  apply (P.refine r).descend.unique (P.refine r).point_spec
  change (r ≫ P.f) ≫ spec P.point = r ≫ P.chart
  rw [Category.assoc, P.point_spec]

/-- Pulling the geometric arrow back along any map of covers preserves the class. -/
theorem classOf_refine (P : Presentation) (r : Y ⟶ P.X) [Etale (r ≫ P.f)]
    [Surjective (r ≫ P.f)] : classOf (P.refine r) = classOf P := by
  obtain ⟨A, _, _, x, he, hs⟩ := affine_refinement (r ≫ P.f)
  let := faithfullyFlat A he hs
  rw [classOf_iff, same_iff, value_eq (P.refine r) x, value_eq P (post r rfl x)]
  exact Prod.ext (P.point_refine r) (congrArg invariant (P.datum.read_refine r rfl x))

/-! ## The original chart and the twelve entries -/

/-- Realization of an affine chart on the scheme fibre product. -/
def present (Z : AtlasPair) : Presentation where
  X := Spec (.of Splitting)
  f := projection R Splitting
  etale := splitting_cover.2.1
  surj := splitting_cover.2.2
  chart := projection R Splitting ≫ spec Z.1
  chart_base := by rw [Category.assoc, spec_over, projection_self, Category.comp_id]
  chart_overlap := pullback.condition_assoc _
  datum := affineDatum Z.2

theorem point_present (Z : AtlasPair) : (present Z).point = Z.1 :=
  (present Z).descend.unique (present Z).point_spec rfl

theorem value_present (Z : AtlasPair) : value (present Z) = classify Z := by
  let := splitting_algebra.2.2
  rw [value_eq (present Z) (asTest (AlgHom.id R Splitting))]
  rw [point_present]
  change (Z.1, invariant ((affineDatum Z.2).read _)) = _
  rw [read_affine, TorsorRefinement.pull_id]
  obtain ⟨u, hu⟩ := coefficient_spec Z.2
  exact Prod.ext rfl ((congrArg invariant (show Z.2 = u.cocycle from Cocycle.ext hu)).trans
    (invariant_frame _ u))

def listed (p : AffineEntry) : Classes := classOf (present (listedAtlasPair p))

/-- Classification of scheme presentations by the descended point and square class. -/
def integralEquiv : Classes ≃ IntegralClasses := by
  refine Equiv.ofBijective (Quotient.lift value (fun P Q h ↦ (same_iff P Q).mp h)) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun P Q h ↦ (classOf_iff P Q).mpr ((same_iff P Q).mpr h)
  · intro v
    obtain ⟨p, rfl⟩ := listedClass_bijective.surjective v
    refine ⟨listed p, ?_⟩
    exact (value_present _).trans (atlasIntegralEquiv_listed p)

def affineEquiv : Classes ≃ AffineClasses := integralEquiv.trans integralToAffineClasses

/-- Test the comparison with an actual rational affine pair on any faithfully
flat affine refinement. The witness is a root of a dyadic unit whose Kummer
algebra is equivariantly isomorphic to the given rational torsor. -/
theorem affineEquiv_eq_iff (P : Presentation) [Module.FaithfullyFlat R A] (x : Test P.f A)
    (Z : EligibleAffinePair) : affineEquiv (classOf P) = affineClassOf Z ↔
    ∃ a : Rˣ, ∃ u : Frame A (a : R), P.datum.read x = u.cocycle ∧
      genericPoint P.point = Z.val.point ∧ Z.val.torsor.HasModel ((a : R) : ℚ) := by
  change integralToAffineClasses (value P) = _ ↔ _
  rw [value_eq P x]
  constructor
  · intro h
    obtain ⟨a, u, hu⟩ := realize (P.datum.read x)
    rw [hu, invariant_frame a] at h
    exact ⟨a, u, hu, (integralToAffineClasses_eq_iff _ a Z).mp h⟩
  · rintro ⟨a, u, hu, h⟩
    rw [hu, invariant_frame a]
    exact (integralToAffineClasses_eq_iff _ a Z).mpr h

theorem listed_eq (p : AffineEntry) : affineEquiv (listed p) = listedAffineClass p := by
  change integralToAffineClasses (value (present (listedAtlasPair p))) = _
  rw [value_present]
  exact atlasAffineEquiv_listed p

theorem listed_bijective : Function.Bijective listed := by
  have h : affineEquiv ∘ listed = affineClassesEquiv := funext listed_eq
  have e : listed = affineEquiv.symm ∘ affineClassesEquiv := by
    rw [← h]
    exact funext fun p ↦ (affineEquiv.symm_apply_apply (listed p)).symm
  rw [e]
  exact affineEquiv.symm.bijective.comp affineClassesEquiv.bijective

theorem exactly_once (P : Presentation) :
    ∃! p : AffineEntry, Same (present (listedAtlasPair p)) P :=
  (existsUnique_congr fun p ↦ classOf_iff (present (listedAtlasPair p)) P).mp
    (((Function.bijective_iff_existsUnique _).mp listed_bijective) (classOf P))

/-- The quotient is over varying, possibly non-affine, surjective étale schemes.
The comparison with the eligible rational affine pairs preserves each list entry. -/
theorem twelve_descent :
    Nat.card Classes = 12 ∧ Function.Bijective listed ∧
    (∀ p, affineEquiv (listed p) = listedAffineClass p) ∧
    ∀ P : Presentation, ∃! p : AffineEntry, Same (present (listedAtlasPair p)) P :=
  ⟨(Nat.card_congr affineEquiv).trans affineClasses_card, listed_bijective, listed_eq, exactly_once⟩

end Q478.Twelve.TwelveDescent
