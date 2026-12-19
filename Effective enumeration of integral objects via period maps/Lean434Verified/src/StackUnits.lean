import StackTransport

/-!
# Recognising the supplied unit and inverse of an étale atlas

Given geometric faithfulness and composition, the groupoid laws on `D` are
characterised by the images of the given unit and inverse at geometric points.
Equivalently one can test idempotence and regularity there, or check just two
inclusions of ordinary point sets in the range of the unit. The open diagonal
of the source detects equality even on nonreduced schemes. Only the final
identification of the atlas from `Tests.yoneda` uses stack descent.
-/
open AlgebraicGeometry CategoryTheory Limits Opposite Bicategory Bridge434.Cech
open Positive.Output.AtlasComparison Positive.Output.AtlasYoneda
namespace Positive.Output.StackTransport
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {S : Scheme.{0}} {F : Target S} {D : Atlas S} {W : Over S}

/-- The input section at a chart point. -/
def unitAt (D : Atlas S) (x : W ⟶ (diagram D).chart) : (diagram D).Fibre x x :=
  ⟨x.left ≫ D.unit, by change _ ≫ D.s = _; rw [Category.assoc, D.unit_s]; exact Category.comp_id _,
    by change _ ≫ D.t = _; rw [Category.assoc, D.unit_t]; exact Category.comp_id _⟩

/-- The given reversal, with its endpoints interchanged. -/
def reverseAt (D : Atlas S) {x y : W ⟶ (diagram D).chart} (r : (diagram D).Fibre x y) :
    (diagram D).Fibre y x :=
  ⟨r.val ≫ D.inv, by change _ ≫ D.s = _; rw [Category.assoc, D.inv_s]; exact r.property.2,
    by change _ ≫ D.t = _; rw [Category.assoc, D.inv_t]; exact r.property.1⟩

/-- The arrow at a point of `R`, with canonical endpoints over the base. -/
def arrowAt (D : Atlas S) {X : Scheme.{0}} (u : X ⟶ D.R) :
    (diagram D).Fibre (leg (diagram D).arrows u ≫ (diagram D).src)
      (leg (diagram D).arrows u ≫ (diagram D).tgt) := ⟨u, rfl, rfl⟩

section Images
variable {A : Value F (diagram D).chart}
  (α : (res F (diagram D).src).obj A ≅ (res F (diagram D).tgt).obj A)

/-- Only the image of the unit on geometric chart points is prescribed. -/
def GeometricUnit : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (u : Spec (.of Ω) ⟶ D.U),
  evaluate α _ _ (unitAt D (leg (diagram D).chart u)) = Iso.refl _

/-- The reversal has the inverse image under evaluation on geometric arrows. -/
def GeometricInverse : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (u : Spec (.of Ω) ⟶ D.R),
  evaluate α _ _ (reverseAt D (arrowAt D u)) = (evaluate α _ _ (arrowAt D u)).symm
end Images

/-- The raw multiplication in the fibre with prescribed endpoints. -/
def joinAt (D : Atlas S) {x y z : W ⟶ (diagram D).chart}
    (r : (diagram D).Fibre x y) (s : (diagram D).Fibre y z) : (diagram D).Fibre x z :=
  ⟨D.join r.val s.val (r.property.2.trans s.property.1.symm),
    by change _ ≫ D.s = _; rw [Atlas.join_s]; exact r.property.1,
    by change _ ≫ D.t = _; rw [Atlas.join_t]; exact s.property.2⟩

section Points
variable {A : Value F (diagram D).chart}
  {α : (res F (diagram D).src).obj A ≅ (res F (diagram D).tgt).obj A}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] {b : Spec (.of Ω) ⟶ S}

/-- Exchange the canonical structure morphism of a point for a specified one. -/
private theorem leg_induction {T : Over S} {X : Scheme.{0}}
    {motive : ∀ {a : X ⟶ S}, (Over.mk a ⟶ T) → Prop}
    (step : ∀ u : X ⟶ T.left, motive (leg T u))
    {a : X ⟶ S} (j : Over.mk a ⟶ T) : motive j := by
  suffices ∀ (u : X ⟶ T.left) (w : u ≫ T.hom = a), motive (Over.homMk u w) from
    this j.left (Over.w j)
  clear j
  intro u w
  subst a
  exact step u

theorem GeometricUnit.atPoint (hu : GeometricUnit (D := D) α)
    (x : Over.mk b ⟶ (diagram D).chart) : evaluate α _ _ (unitAt D x) = Iso.refl _ := by
  induction x using leg_induction with
  | step u => exact hu Ω u

private theorem composition_pre (hm : GeometricComposition (D := D) α)
    (j : Over.mk b ⟶ (diagram D).pairs) (x y z : Over.mk b ⟶ (diagram D).chart)
    (hx : j ≫ (diagram D).start = x) (hy : j ≫ (diagram D).middle = y)
    (hz : j ≫ (diagram D).finish = z) :
    let m : (diagram D).Fibre (diagram D).start (diagram D).finish := ⟨D.mul, D.mul_s, D.mul_t⟩
    evaluate α _ _ (Diagram.pre m j x z hx hz) =
      evaluate α _ _ (Diagram.pre (diagram D).lhs j x y hx hy) ≪≫
      evaluate α _ _ (Diagram.pre (diagram D).rhs j y z hy hz) := by
  subst x y z
  induction j using leg_induction with
  | step u => exact hm Ω u

/-- The geometric test on the pair scheme works for all prescribed endpoints. -/
theorem GeometricComposition.atPoint (hm : GeometricComposition (D := D) α)
    {x y z : Over.mk b ⟶ (diagram D).chart} (r : (diagram D).Fibre x y)
    (s : (diagram D).Fibre y z) : evaluate α _ _ (joinAt D r s) =
      evaluate α _ _ r ≪≫ evaluate α _ _ s := by
  let G := diagram D
  let f := pullback.lift r.val s.val (r.property.2.trans s.property.1.symm)
  let j : Over.mk b ⟶ G.pairs := liftLeg (Diagram.base r) f (pullback.lift_fst ..)
  have hj : j ≫ G.first = Diagram.base r := Over.OverMorphism.ext (pullback.lift_fst ..)
  have hk : j ≫ G.second = Diagram.base s := Over.OverMorphism.ext (pullback.lift_snd ..)
  have hx : j ≫ G.start = x := by rw [Diagram.start, ← Category.assoc, hj, Diagram.base_src]
  have hy : j ≫ G.middle = y := by rw [Diagram.middle, ← Category.assoc, hj, Diagram.base_tgt]
  have hz : j ≫ G.finish = z := by rw [Diagram.finish, ← Category.assoc, hk, Diagram.base_tgt]
  have h := composition_pre hm j x y z hx hy hz
  dsimp only at h
  rw [show Diagram.pre G.lhs j x y hx hy = r from Subtype.ext (pullback.lift_fst ..),
    show Diagram.pre G.rhs j y z hy hz = s from Subtype.ext (pullback.lift_snd ..)] at h
  exact h

variable (hf : GeometricFaithful α) (hm : GeometricComposition (D := D) α)
  (hu : GeometricUnit (D := D) α) (hi : GeometricInverse (D := D) α)

include hf hm hu in
private theorem unit_point (u : Spec (.of Ω) ⟶ D.R) :
    D.join (u ≫ D.s ≫ D.unit) u (by simp) = u ∧
    D.join u (u ≫ D.t ≫ D.unit) (by simp) = u := by
  let x := leg (diagram D).arrows u ≫ (diagram D).src
  let y := leg (diagram D).arrows u ≫ (diagram D).tgt
  let r := arrowAt D u
  have inj := hf Ω _ x y
  constructor
  · have h : joinAt D (unitAt D x) r = r := inj (by
      rw [hm.atPoint, hu.atPoint, Iso.refl_trans])
    refine Eq.trans ?_ (congrArg Subtype.val h)
    exact Datum.join_congr (D := D) (Category.assoc ..).symm rfl
  · have h : joinAt D r (unitAt D y) = r := inj (by
      rw [hm.atPoint, hu.atPoint, Iso.trans_refl])
    refine Eq.trans ?_ (congrArg Subtype.val h)
    exact Datum.join_congr (D := D) rfl (Category.assoc ..).symm

include hf hm hu hi in
private theorem inverse_point (u : Spec (.of Ω) ⟶ D.R) :
    D.join u (u ≫ D.inv) (by simp) = u ≫ D.s ≫ D.unit ∧
    D.join (u ≫ D.inv) u (by simp) = u ≫ D.t ≫ D.unit := by
  let x := leg (diagram D).arrows u ≫ (diagram D).src
  let y := leg (diagram D).arrows u ≫ (diagram D).tgt
  let r := arrowAt D u
  have hi' : evaluate α _ _ (reverseAt D r) = (evaluate α _ _ r).symm := hi Ω u
  constructor
  · have h : joinAt D r (reverseAt D r) = unitAt D x := hf Ω _ x x (by
      rw [hm.atPoint, hi', Iso.self_symm_id, hu.atPoint])
    exact (congrArg Subtype.val h).trans (Category.assoc ..)
  · have h : joinAt D (reverseAt D r) r = unitAt D y := hf Ω _ y y (by
      rw [hm.atPoint, hi', Iso.symm_self_id, hu.atPoint])
    exact (congrArg Subtype.val h).trans (Category.assoc ..)

include hf hm in
private theorem assoc_point (a c d : Spec (.of Ω) ⟶ D.R)
    (h : a ≫ D.t = c ≫ D.s) (k : c ≫ D.t = d ≫ D.s) :
    D.join (D.join a c h) d (by simp [k]) = D.join a (D.join c d k) (by simp [h]) := by
  let G := diagram D
  let j := leg G.arrows a
  let x := j ≫ G.src
  let y := j ≫ G.tgt
  let z := liftLeg y c h.symm ≫ G.tgt
  let w := liftLeg z d k.symm ≫ G.tgt
  let r : G.Fibre x y := ⟨a, rfl, rfl⟩
  let s : G.Fibre y z := ⟨c, h.symm, rfl⟩
  let t : G.Fibre z w := ⟨d, k.symm, rfl⟩
  have e : joinAt D (joinAt D r s) t = joinAt D r (joinAt D s t) := by
    apply hf Ω _ x w
    rw [hm.atPoint, hm.atPoint, hm.atPoint, hm.atPoint, Iso.trans_assoc]
  exact congrArg Subtype.val e

include hf hm hu in
/-- This implication needs no information about the reversal. -/
theorem leftUnit_of_geometric : LeftUnit D := by
  intro T a
  apply etale_ext D.s _ _ (by simp)
  intro Ω _ _ u
  rw [Atlas.pre_join]
  refine Eq.trans ?_ (unit_point hf hm hu (u ≫ a)).1
  exact Datum.join_congr (D := D) (Category.assoc ..).symm rfl

include hf hm hu hi in
/-- Faithfulness and the three geometric image tests alone give the laws on
all schemes. No stack condition, fullness, or local lifting is needed. -/
theorem laws_of_geometric : GroupoidLaws D where
  left := leftUnit_of_geometric hf hm hu
  right a := by
    apply etale_ext D.s _ _ (by simp)
    intro Ω _ _ u
    rw [Atlas.pre_join]
    refine Eq.trans ?_ (unit_point hf hm hu (u ≫ a)).2
    exact Datum.join_congr (D := D) rfl (Category.assoc ..).symm
  inverse a := by
    apply etale_ext D.s _ _ (by simp)
    intro Ω _ _ u
    rw [Atlas.pre_join]
    refine Eq.trans ?_ (((inverse_point hf hm hu hi (u ≫ a)).1).trans (Category.assoc ..))
    exact Datum.join_congr (D := D) rfl (Category.assoc ..).symm
  inverse' a := by
    apply etale_ext D.s _ _ (by simp)
    intro Ω _ _ u
    rw [Atlas.pre_join]
    refine Eq.trans ?_ (((inverse_point hf hm hu hi (u ≫ a)).2).trans (Category.assoc ..))
    exact Datum.join_congr (D := D) (Category.assoc ..).symm rfl
  assoc a c d h k := by
    apply etale_ext D.s _ _ (by simp)
    intro Ω _ _ u
    simp only [Atlas.pre_join]
    exact assoc_point hf hm (u ≫ a) (u ≫ c) (u ≫ d) (by simp [h]) (by simp [k])
end Points

section Equations

/-- Check just the square of the supplied loop at each geometric chart point. -/
def GeometricIdempotent (D : Atlas S) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (u : Spec (.of Ω) ⟶ D.U),
    D.join (u ≫ D.unit) (u ≫ D.unit) (by simp) = u ≫ D.unit

/-- The regularity test for the input reversal uses no candidate unit. -/
def GeometricRegular (D : Atlas S) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (a : Spec (.of Ω) ⟶ D.R),
    D.join (D.join a (a ≫ D.inv) (by simp)) a (by simp) = a

private theorem iso_idempotent {C : Type*} [Category* C] {X : C} (i : X ≅ X)
    (h : i ≪≫ i = i) : i = Iso.refl X := by
  apply Iso.ext
  apply (cancel_epi i.hom).mp
  rw [Iso.refl_hom, Category.comp_id]
  exact congrArg Iso.hom h

private theorem iso_regular {C : Type*} [Category* C] {X Y : C} (i : X ≅ Y) (j : Y ≅ X)
    (h : (i ≪≫ j) ≪≫ i = i) : j = i.symm := by
  apply Iso.ext
  apply (cancel_epi i.hom).mp
  apply (cancel_mono i.hom).mp
  rw [Iso.symm_hom, i.hom_inv_id, Category.id_comp]
  exact congrArg Iso.hom h

variable {A : Value F (diagram D).chart}
  {α : (res F (diagram D).src).obj A ≅ (res F (diagram D).tgt).obj A}

/-- Idempotence suffices because evaluation takes values in isomorphisms. -/
theorem GeometricComposition.unit_of_idempotent (hm : GeometricComposition (D := D) α)
    (he : GeometricIdempotent D) : GeometricUnit (D := D) α := by
  intro Ω _ _ u
  let e := unitAt D (leg (diagram D).chart u)
  have h : joinAt D e e = e := Subtype.ext (he Ω u)
  apply iso_idempotent
  exact (hm.atPoint e e).symm.trans (congrArg (evaluate α _ _) h)

/-- Regularity alone determines the inverse image, without testing the unit. -/
theorem GeometricComposition.inverse_of_regular (hm : GeometricComposition (D := D) α)
    (hr : GeometricRegular D) : GeometricInverse (D := D) α := by
  intro Ω _ _ a
  let r := arrowAt D a
  let s := reverseAt D r
  have h : joinAt D (joinAt D r s) r = r := Subtype.ext (hr Ω a)
  apply iso_regular
  have h' := congrArg (evaluate α _ _) h
  rw [hm.atPoint, hm.atPoint] at h'
  exact h'

/-- Both tests on the equations are necessary on any groupoid. -/
theorem equations_of_laws (D : Atlas S) [GroupoidLaws D] :
    GeometricIdempotent D ∧ GeometricRegular D := by
  constructor
  · intro Ω _ _ u
    refine Eq.trans ?_ (GroupoidLaws.left (D := D) (u ≫ D.unit))
    apply Datum.join_congr (D := D) _ rfl
    simp
  · intro Ω _ _ a
    exact (Datum.join_congr (D := D) (GroupoidLaws.inverse (D := D) a) rfl).trans
      (GroupoidLaws.left (D := D) a)

/-- A criterion entirely in terms of the two input equations once geometric
faithfulness and compatibility with multiplication have been checked. -/
theorem laws_iff_equations (hf : GeometricFaithful α) (hm : GeometricComposition (D := D) α) :
    GroupoidLaws D ↔ GeometricIdempotent D ∧ GeometricRegular D := by
  refine ⟨fun _ ↦ equations_of_laws D, ?_⟩
  rintro ⟨he, hr⟩
  exact laws_of_geometric hf hm (hm.unit_of_idempotent he) (hm.inverse_of_regular hr)

theorem laws_iff_geometric (hf : GeometricFaithful α) (hm : GeometricComposition (D := D) α) :
    GroupoidLaws D ↔ GeometricUnit (D := D) α ∧ GeometricInverse (D := D) α := by
  refine ⟨fun h ↦ ?_, fun h ↦ laws_of_geometric hf hm h.1 h.2⟩
  obtain ⟨he, hr⟩ := equations_of_laws D
  exact ⟨hm.unit_of_idempotent he, hm.inverse_of_regular hr⟩
end Equations

section Ranges

/-- A map into an étale scheme is determined by its projection if its
underlying image lies in the range of a specified section. -/
theorem factor_section {X Y B : Scheme.{0}} (p : Y ⟶ B) [Etale p]
    (e : B ⟶ Y) (he : e ≫ p = 𝟙 _) (m : X ⟶ Y) (hr : Set.range m ⊆ Set.range e) :
    m = m ≫ p ≫ e := by
  let d := pullback.diagonal p
  let j := pullback.lift (𝟙 Y) (p ≫ e) (by simp [he] : 𝟙 Y ≫ p = (p ≫ e) ≫ p)
  have h : e ≫ j = e ≫ d := by
    apply pullback.hom_ext
    · simp [j, d]
    · simp [j, d, ← Category.assoc e p e, he]
  have hd : Set.range (m ≫ j) ⊆ Set.range d := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hr ⟨x, rfl⟩
    refine ⟨e y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply, hy, Scheme.Hom.comp_apply]
  have : IsOpenImmersion d := FormallyUnramified.isOpenImmersion_diagonal p
  have hf := IsOpenImmersion.lift_fac d (m ≫ j) hd
  have h₁ := congrArg (fun a ↦ a ≫ pullback.fst p p) hf
  have h₂ := congrArg (fun a ↦ a ≫ pullback.snd p p) hf
  simp only [d, j, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
    Category.comp_id, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact h₁.symm.trans h₂

/-- These inclusions concern only ordinary underlying points. -/
def UnitRange (D : Atlas S) : Prop :=
  Set.range (D.join D.unit D.unit (by simp)) ⊆ Set.range D.unit

def InverseRange (D : Atlas S) : Prop :=
  Set.range (D.join (𝟙 D.R) D.inv (by simp)) ⊆ Set.range D.unit

theorem UnitRange.idempotent (hu : UnitRange D) : GeometricIdempotent D := by
  have h := factor_section D.s D.unit D.unit_s _ hu
  rw [← Category.assoc, Atlas.join_s, D.unit_s, Category.id_comp] at h
  intro Ω _ _ u
  rw [← Atlas.pre_join, h]
  simp

theorem InverseRange.rightInverse (hi : InverseRange D) : RightInverse D := by
  have h := factor_section D.s D.unit D.unit_s _ hi
  rw [← Category.assoc, Atlas.join_s, Category.id_comp] at h
  intro T a
  have e := congrArg (a ≫ ·) h
  rw [Atlas.pre_join] at e
  exact (Datum.join_congr (D := D) (Category.comp_id a).symm rfl).trans e

variable {A : Value F (diagram D).chart}
  {α : (res F (diagram D).src).obj A ≅ (res F (diagram D).tgt).obj A}

/-- Ordinary point-set inclusions suffice in place of both geometric image tests. -/
theorem laws_of_ranges (hf : GeometricFaithful α) (hm : GeometricComposition (D := D) α)
    (hu : UnitRange D) (hi : InverseRange D) : GroupoidLaws D := by
  have hl : LeftUnit D := leftUnit_of_geometric hf hm (hm.unit_of_idempotent hu.idempotent)
  refine (laws_iff_equations hf hm).mpr ⟨hu.idempotent, ?_⟩
  intro Ω _ _ a
  exact (Datum.join_congr (D := D) (hi.rightInverse a) rfl).trans (hl a)

theorem laws_iff_ranges (hf : GeometricFaithful α) (hm : GeometricComposition (D := D) α) :
    GroupoidLaws D ↔ UnitRange D ∧ InverseRange D := by
  refine ⟨fun h ↦ ?_, fun h ↦ laws_of_ranges hf hm h.1 h.2⟩
  constructor
  · have e : D.join D.unit D.unit (by simp) = D.unit := by
      refine Eq.trans ?_ (GroupoidLaws.left (D := D) D.unit)
      apply Datum.join_congr (D := D) _ rfl
      simp
    unfold UnitRange
    rw [e]
  · have e : D.join (𝟙 D.R) D.inv (by simp) = D.s ≫ D.unit := by
      simpa using GroupoidLaws.inverse (D := D) (𝟙 D.R)
    unfold InverseRange
    rw [e]
    rintro _ ⟨x, rfl⟩
    exact ⟨D.s x, rfl⟩
end Ranges

section Identifications
variable (P : Representation F (diagram D))

theorem unit_image_iff (x : W ⟶ (diagram D).chart) :
    evaluate P.univ _ _ (unitAt D x) = Iso.refl _ ↔ x.left ≫ P.unit = x.left ≫ D.unit := by
  rw [← P.classify_id x, ← (P.classify x x).injective.eq_iff, P.classify_evaluate]
  exact ⟨fun h ↦ congrArg Subtype.val h.symm, fun h ↦ Subtype.ext h.symm⟩

theorem inverse_image_iff {x y : W ⟶ (diagram D).chart} (r : (diagram D).Fibre x y) :
    evaluate P.univ _ _ (reverseAt D r) = (evaluate P.univ _ _ r).symm ↔
      r.val ≫ P.inversion = r.val ≫ D.inv := by
  rw [← P.classify_inv x y r, ← (P.classify y x).injective.eq_iff, P.classify_evaluate]
  exact ⟨fun h ↦ congrArg Subtype.val h.symm, fun h ↦ Subtype.ext h.symm⟩

/-- Detection works independently of the multiplication and inverse. -/
theorem geometricUnit_iff : GeometricUnit (D := D) P.univ ↔ P.unit = D.unit := by
  constructor
  · intro h
    apply etale_ext D.s _ _ (P.atlas.unit_s.trans D.unit_s.symm)
    intro Ω _ _ u
    exact (unit_image_iff P (leg (diagram D).chart u)).mp (h Ω u)
  · intro h Ω _ _ u
    exact (unit_image_iff P _).mpr (congrArg (u ≫ ·) h)

/-- Detection works independently of the multiplication and unit. -/
theorem geometricInverse_iff : GeometricInverse (D := D) P.univ ↔ P.inversion = D.inv := by
  constructor
  · intro h
    apply etale_ext D.s _ _ (P.atlas.inv_s.trans D.inv_s.symm)
    intro Ω _ _ u
    exact (inverse_image_iff P (arrowAt D u)).mp (h Ω u)
  · intro h Ω _ _ u
    exact (inverse_image_iff P (arrowAt D u)).mpr (congrArg (u ≫ ·) h)

/-- The atlas is recovered with the original maps, without groupoid laws on `D`. -/
theorem recover_geometric (hc : P.Cocycle) (hu : GeometricUnit (D := D) P.univ)
    (hi : GeometricInverse (D := D) P.univ) : P.atlas = D := by
  have h₁ := (geometricUnit_iff P).mp hu
  have h₂ := (geometricInverse_iff P).mp hi
  have h₃ := P.cocycle_iff.mp hc
  cases D
  unfold Representation.atlas
  congr 1
end Identifications

namespace Tests
variable (t : Tests F D)

theorem recover_of_geometric [F.IsStack (Scheme.etaleTopology.over S)]
    (hu : GeometricUnit (D := D) t.arrow) (hi : GeometricInverse (D := D) t.arrow) :
    t.yoneda.atlas = D :=
  recover_geometric t.yoneda t.coherent hu hi

theorem laws_of_geometric (hu : GeometricUnit (D := D) t.arrow)
    (hi : GeometricInverse (D := D) t.arrow) : GroupoidLaws D :=
  StackTransport.laws_of_geometric t.separate t.multiply hu hi

theorem one_sided_of_geometric (hu : GeometricUnit (D := D) t.arrow)
    (hi : GeometricInverse (D := D) t.arrow) : LeftUnit D ∧ RightInverse D := by
  have := t.laws_of_geometric hu hi
  exact ⟨fun r ↦ GroupoidLaws.left r, fun r ↦ GroupoidLaws.inverse r⟩

include t in
theorem laws_of_equations (he : GeometricIdempotent D) (hr : GeometricRegular D) :
    GroupoidLaws D :=
  (laws_iff_equations t.separate t.multiply).mpr ⟨he, hr⟩

include t in
theorem laws_of_ranges (hu : UnitRange D) (hi : InverseRange D) : GroupoidLaws D :=
  StackTransport.laws_of_ranges t.separate t.multiply hu hi

include t in
/-- Direct inputs for `Tests.laws` from two inclusions of ordinary point sets. -/
theorem one_sided_of_ranges (hu : UnitRange D) (hi : InverseRange D) :
    LeftUnit D ∧ RightInverse D :=
  ⟨leftUnit_of_geometric t.separate t.multiply (t.multiply.unit_of_idempotent hu.idempotent),
    hi.rightInverse⟩

theorem recover_of_ranges [F.IsStack (Scheme.etaleTopology.over S)]
    (hu : UnitRange D) (hi : InverseRange D) : t.yoneda.atlas = D := by
  obtain ⟨hl, hr⟩ := t.one_sided_of_ranges hu hi
  exact recover_raw t.yoneda t.coherent hl hr
end Tests
end
end Positive.Output.StackTransport
