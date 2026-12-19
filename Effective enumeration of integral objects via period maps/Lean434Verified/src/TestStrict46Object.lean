import TestStrict46Laws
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

section General
variable {T X : Scheme.{0}} {a : X ⟶ B.U} (u : pullback B.t a ⟶ X)
    (su : u ≫ a = pullback.fst B.t a ≫ B.s)

theorem eval_congr {r s : T ⟶ B.R} {x y : T ⟶ X} (i : r = s) (j : x = y)
    {h : r ≫ B.t = x ≫ a} {k : s ≫ B.t = y ≫ a} : eval u r x h = eval u s y k := by
  subst s; subst y; rfl

theorem pair_of_edges {v : T ⟶ (pairScheme I).X} {x y z : T ⟶ X} {h : v ≫ pairEnd I = x ≫ a}
    {r s t : T ⟶ B.R} (hr : r = v ≫ (oneLeg I).hom) (hs : s = v ≫ (twoLeg I).hom)
    (ht : t = v ≫ (mult I).hom)
    (hy : Whole.Carries u s x y) (hz : Whole.Carries u r y z) (hw : Whole.Carries u t x z) :
    PairLaw u su v x h := by
  obtain ⟨k,ky⟩ := hy
  obtain ⟨l,lz⟩ := hz
  obtain ⟨m,mz⟩ := hw
  have e : eval u (v ≫ (twoLeg I).hom) x ((Category.assoc ..).trans h) = y :=
    (eval_congr u hs.symm rfl (k := k)).trans ky
  exact ((eval_congr u hr.symm e (k := l)).trans lz).trans
    ((eval_congr u ht.symm rfl (k := m)).trans mz).symm
end General

theorem unit_forget : (unitArrow E).hom ≫ E.d = ((unitArrow E).hom ≫ E.v) ≫ A.q ≫ B.unit := by
  let d := (pullback.snd (forget E) I.unit).hom
  have w : (unitArrow E).hom ≫ E.d = d ≫ B.unit := (SFT.pullback_hom (forget E) I.unit).w
  rw [← Category.assoc ((unitArrow E).hom ≫ E.v),Category.assoc (unitArrow E).hom E.v,
    E.right,← Category.assoc (unitArrow E).hom,w,Category.assoc d B.unit,B.unit_t,Category.comp_id]

/-- A lift of the source leg is forced to agree with the chosen comparison,
regardless of how `E` was constructed. -/
theorem forced (a : pullback B.t A.q ⟶ A.N.Y) (sa : a ≫ A.q = pullback.fst B.t A.q ≫ B.s) :
    comparison E ≫ a = E.u := by
  have := A.resolves.projective
  have := IsProjective.isProper A.q
  have := Smooth.isReduced E.T.π
  have : IsDominant E.T.j := ⟨E.T.dense⟩
  have k : (comparison E ≫ a) ≫ A.q = E.u ≫ A.q := by
    rw [Category.assoc (comparison E),sa,pullback.lift_fst_assoc,E.left]
  apply ext_of_isDominant_of_isSeparated A.q k E.T.j
  let i := IsOpenImmersion.lift A.U.ι (A.arrowOpen.ι ≫ B.s) (by
    rw [A.U.range_ι]; rintro _ ⟨z,rfl⟩; exact z.property.1)
  have hi : i ≫ A.U.ι = A.arrowOpen.ι ≫ B.s := IsOpenImmersion.lift_fac ..
  have l : (E.T.j ≫ E.u) ≫ A.q = i ≫ A.U.ι := by
    rw [Category.assoc E.T.j E.u,E.left,← Category.assoc E.T.j E.d,E.resolves.comm,hi]
  exact unique_over_open A.resolves.isPullback (by rw [Category.assoc E.T.j _ A.q,k,← Category.assoc E.T.j]; exact l) l

theorem source_of_factor (a : pullback B.t A.q ⟶ A.N.Y) (ha : comparison E ≫ a = E.u) (oa : a ≫ A.N.π = pullback.snd B.t A.q ≫ A.N.π) :
    a ≫ A.q = pullback.fst B.t A.q ≫ B.s := by
  have : IsSFT I.obj.π := I.objFT
  have := Smooth.isReduced (pullback.snd B.t A.q ≫ A.N.π)
  have := comparison_dom E
  have h : comparison E ≫ a ≫ A.q = comparison E ≫ pullback.fst B.t A.q ≫ B.s := by
    rw [← Category.assoc (comparison E),ha,E.left,pullback.lift_fst_assoc]
  have ov : (a ≫ A.q) ≫ I.obj.π = (pullback.fst B.t A.q ≫ B.s) ≫ I.obj.π := by
    rw [Category.assoc a,A.resolves.over,oa,← A.resolves.over,← Category.assoc (pullback.snd B.t A.q),
      ← pullback.condition,Category.assoc,Category.assoc]
    exact congrArg (pullback.fst B.t A.q ≫ ·) I.compat.symm
  exact ext_of_isDominant_of_isSeparated I.obj.π ov (comparison E) h

theorem object_action (Q : PairResolution E) (a : pullback B.t A.q ⟶ A.N.Y)
    (ha : comparison E ≫ a = E.u) (oa : a ≫ A.N.π = pullback.snd B.t A.q ≫ A.N.π) :
    ∃ C : AtlasAction B A.q A.N.π, C.act = a := by
  have sa := source_of_factor E a ha oa
  have := IsQuasiProjective.isSeparated A.N.π
  have := unit_dom E
  have := pair_dom E Q
  have act {T : Scheme.{0}} (i : T ⟶ E.T.Y) : Whole.Carries a (i ≫ E.d) (i ≫ E.v) (i ≫ E.u) := by
    refine ⟨by rw [Category.assoc i E.d,← E.right,Category.assoc i E.v],?_⟩
    have eq := congrArg (i ≫ ·) (show eval a E.d E.v E.right.symm = E.u from ha)
    rw [pre_eval] at eq; exact eq
  apply action a sa oa ((unitArrow E).hom ≫ E.v) _ Q.p.hom _ (pair_lift E Q)
  · have m : Q.a.hom ≫ E.v = Q.b.hom ≫ E.u := congrArg SFT.Hom.hom Q.triangles.1
    have l : Q.c.hom ≫ E.u = Q.a.hom ≫ E.u := congrArg SFT.Hom.hom Q.triangles.2.1
    have r : Q.c.hom ≫ E.v = Q.b.hom ≫ E.v := congrArg SFT.Hom.hom Q.triangles.2.2
    apply pair_of_edges a sa (r := Q.a.hom ≫ E.d) (s := Q.b.hom ≫ E.d) (t := Q.c.hom ≫ E.d)
      (congrArg SFT.Hom.hom Q.fst) (congrArg SFT.Hom.hom Q.snd) (congrArg SFT.Hom.hom Q.mul)
      (act Q.b.hom) (z := Q.a.hom ≫ E.u)
    · rw [← m]; exact act Q.a.hom
    · rw [← r,← l]; exact act Q.c.hom
  · have k := act (unitArrow E).hom
    rw [unit_forget E,← show (unitArrow E).hom ≫ E.v = (unitArrow E).hom ≫ E.u from
      congrArg SFT.Hom.hom (unit_endpoint E)] at k
    exact k.choose_spec
end Positive.TheoremSix.Isolated.Strict46
