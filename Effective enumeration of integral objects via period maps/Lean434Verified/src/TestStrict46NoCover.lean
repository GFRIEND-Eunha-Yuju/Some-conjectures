import TestStrict46Obstruction
import SixIsolatedTransfer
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
variable {Y : SchFT ℂ} {q : Y ⟶ model A.N.π}

/-- Even a putative source lift *only on the cover*, with no law and no
specified comparison isomorphism, agrees over E after projecting to N. -/
theorem forced_on_cover [Etale q.hom] (b : pullback B.t (q.hom ≫ A.q) ⟶ Y.X)
    (sb : b ≫ q.hom ≫ A.q = pullback.fst B.t (q.hom ≫ A.q) ≫ B.s) :
    (toFrame E q).hom ≫ b ≫ q.hom = (pullback.fst (target E) q).hom ≫ E.u := by
  have := A.resolves.projective
  have := IsProjective.isProper A.q
  let r := (pullback.fst (target E) q).hom
  have : Etale r := MorphismProperty.of_isPullback (P := @Etale)
    (SFT.pullback_hom (target E) q).flip inferInstance
  have := Smooth.isReduced (r ≫ E.T.π)
  have : IsDominant E.T.j := ⟨E.T.dense⟩
  let i := pullback.fst r E.T.j
  let k := pullback.snd r E.T.j
  have : IsDominant i := isDominant_fst_of_isPullback_open (IsPullback.of_hasPullback r E.T.j) r.isOpenMap
  have h : ((toFrame E q).hom ≫ b ≫ q.hom) ≫ A.q = (r ≫ E.u) ≫ A.q := by
    rw [Category.assoc,Category.assoc b,sb,Category.assoc r E.u,E.left]
    exact (pullback.lift_fst_assoc ..).trans (Category.assoc ..)
  apply ext_of_isDominant_of_isSeparated A.q h i
  let l := IsOpenImmersion.lift A.U.ι (A.arrowOpen.ι ≫ B.s) (by
    rw [A.U.range_ι]; rintro _ ⟨z,rfl⟩; exact z.property.1)
  have hl : l ≫ A.U.ι = A.arrowOpen.ι ≫ B.s := IsOpenImmersion.lift_fac ..
  have w : (i ≫ r ≫ E.u) ≫ A.q = (k ≫ l) ≫ A.U.ι := by
    rw [Category.assoc i,Category.assoc r E.u,E.left,← Category.assoc i r,
      show i ≫ r = k ≫ E.T.j from pullback.condition,Category.assoc k l,hl,
      Category.assoc k E.T.j,← Category.assoc E.T.j E.d,E.resolves.comm]
  exact unique_over_open A.resolves.isPullback (by rw [Category.assoc i _ A.q,h,← Category.assoc i]; exact w) w

/-- The obstruction survives every finite étale surjective cover; it
cannot be avoided by a better choice of finite quotient or of transport. -/
theorem no_cover (h : Obstruction E) [Etale q.hom] [IsFinite q.hom] [Surjective q.hom] :
    ¬ ∃ b : pullback B.t (q.hom ≫ A.q) ⟶ Y.X,
      b ≫ q.hom ≫ A.q = pullback.fst B.t (q.hom ≫ A.q) ≫ B.s := by
  rintro ⟨b,sb⟩
  obtain ⟨⟨x,_,_,_,_,_,inf⟩,_⟩ := h
  have ob : b ≫ Y.π = (frameChart q).π := by
    rw [← q.over]
    change b ≫ q.hom ≫ A.N.π = _
    refine (congrArg (fun t : A.N.Y ⟶ Sp ℂ ↦ b ≫ q.hom ≫ t) A.resolves.over.symm).trans ?_
    rw [← Category.assoc q.hom,← Category.assoc b,sb]
    have a : pullback.fst B.t (q.hom ≫ A.q) ≫ B.s = (baseChange q).hom ≫ (chartSource A).hom :=
      (pullback.lift_fst_assoc ..).symm
    rw [a,Category.assoc,(chartSource A).over,(baseChange q).over]
  let l : frameChart q ⟶ Y := ⟨b,ob⟩
  let r := pullback.fst (target E) q
  have : Surjective r.hom := MorphismProperty.of_isPullback (P := @Surjective)
    (SFT.pullback_hom (target E) q).flip inferInstance
  have : IsFinite (baseChange q).hom := MorphismProperty.of_isPullback (P := @IsFinite)
    (down_square B.t A.q q.hom).flip inferInstance
  have a : toFrame E q ≫ l ≫ q = r ≫ source E := SFT.Hom.ext (forced_on_cover E b sb)
  have c : toFrame E q ≫ baseChange q = r ≫ toChart E := SFT.Hom.ext (frame_square E q).w.symm
  apply inf
  refine ((Set.finite_coe_iff.mp ((baseChange q).finite_pointsFiber x)).image (l ≫ q).pt).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨t,rfl⟩ : z ∈ range r.pt := (r.hom.mem_range_an r.over z).mpr (r.hom.surjective _)
  refine ⟨(toFrame E q).pt t,?_,?_⟩
  · change (baseChange q).pt ((toFrame E q).pt t) = x
    rw [← SFT.pt_comp,c,SFT.pt_comp]; exact hz
  · rw [← SFT.pt_comp,a,SFT.pt_comp]

theorem obstruction_dim (h : Obstruction E) : 1 < topologicalKrullDim B.U := by
  by_contra! hd
  have : IsFinite (projection A).hom := finite_resolution_of_curve A.resolves hd
  obtain ⟨⟨x,_,sub,_,_,_,inf⟩,_⟩ := h
  exact inf ((Set.finite_coe_iff.mp ((projection A).finite_pointsFiber ((chartSource A).pt x))).subset sub)
end Positive.TheoremSix.Isolated.Strict46
