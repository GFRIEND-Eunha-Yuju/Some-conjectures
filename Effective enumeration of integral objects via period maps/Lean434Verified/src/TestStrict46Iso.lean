import TestStrict46Action
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.PathGeneration Positive.Resolved
open Q478.Res Q478.Res.Glue
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46
open Frame44
open Part.Arrows
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} (E : A.Arrows)
open Whole

/-- For an étale chart, an endomorphism over the arrow coordinate is
forced to be the identity. Only the dense isomorphism locus is used. -/
theorem fixed {m : B.R ⟶ B.U} [Etale m] (x : pullback m A.q ⟶ A.N.Y)
    (h : x ≫ A.q = pullback.fst m A.q ≫ m) : x = pullback.snd m A.q := by
  have := A.resolves.projective
  have := IsProjective.isProper A.q
  have := Smooth.isReduced (pullback.snd m A.q ≫ A.N.π)
  let z := pullback.snd m A.q
  let i := pullback.fst z A.N.j
  let k := pullback.snd z A.N.j
  have : IsDominant A.N.j := ⟨A.N.dense⟩
  have : IsDominant i := isDominant_fst_of_isPullback_open (IsPullback.of_hasPullback z A.N.j) z.isOpenMap
  have e : x ≫ A.q = z ≫ A.q := h.trans pullback.condition
  apply ext_of_isDominant_of_isSeparated A.q e i
  have w : (i ≫ z) ≫ A.q = k ≫ A.U.ι := by
    rw [show i ≫ z = k ≫ A.N.j from pullback.condition,Category.assoc,A.resolves.comm]
  exact unique_over_open A.resolves.isPullback (by rw [Category.assoc i x,e,← Category.assoc i]; exact w) w

section Modification
variable (C : AtlasAction B A.q A.N.π)

abbrev forward := pullback.lift (pullback.fst B.t A.q) C.act C.source.symm

abbrev viaInv := pullback.lift (pullback.fst B.s A.q ≫ B.inv) (pullback.snd B.s A.q)
  (show _ ≫ B.t = _ ≫ A.q by rw [Category.assoc,B.inv_t,pullback.condition])

abbrev backwardMap := pullback.lift (pullback.fst B.s A.q) (viaInv (A := A) ≫ C.act)
  (show _ ≫ B.t = _ ≫ A.q by rw [Category.assoc,C.source,pullback.lift_fst_assoc,Category.assoc,B.inv_s])

/-- Inversion on the atlas need only switch the two legs. The inverse
identities upstairs follow from rigidity, not from `GroupoidLaws`. -/
def modificationIso : pullback B.t A.q ≅ pullback B.s A.q where
  hom := forward C
  inv := backwardMap C
  hom_inv_id := by
    have k : (forward C ≫ backwardMap C) ≫ pullback.fst B.t A.q = pullback.fst B.t A.q := by
      rw [Category.assoc,pullback.lift_fst,pullback.lift_fst]
    apply pullback.hom_ext
    · rw [k,Category.id_comp]
    · rw [Category.id_comp]; apply fixed (A := A)
      rw [Category.assoc,← pullback.condition,← Category.assoc,k]
  inv_hom_id := by
    have k : (backwardMap C ≫ forward C) ≫ pullback.fst B.s A.q = pullback.fst B.s A.q := by
      rw [Category.assoc,pullback.lift_fst,pullback.lift_fst]
    apply pullback.hom_ext
    · rw [k,Category.id_comp]
    · rw [Category.id_comp]; apply fixed (A := A)
      rw [Category.assoc,← pullback.condition,← Category.assoc,k]

abbrev leftComparison := pullback.lift E.d E.u E.left.symm

theorem left_eq : leftComparison E = comparison E ≫ (modificationIso C).hom := by
  change _ = comparison E ≫ forward C
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,pullback.lift_fst,pullback.lift_fst]
  · rw [Category.assoc,pullback.lift_snd,pullback.lift_snd,forced E _ C.source]
end Modification
end Positive.TheoremSix.Isolated.Strict46
