import TestStrict46Object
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
  (e : pullback (source E) q ≅ pullback (target E) q)
  (he : e.hom ≫ pullback.fst (target E) q = pullback.fst (source E) q)
  (b : pullback B.t (q.hom ≫ A.q) ⟶ Y.X)
  (hb : (toFrame E q).hom ≫ b = (e.inv ≫ pullback.snd (source E) q).hom)
  (sb : b ≫ q.hom ≫ A.q = pullback.fst B.t (q.hom ≫ A.q) ≫ B.s)

include hb in
theorem frame_reverse {W : Scheme.{0}} (r : W ⟶ E.T.Y) (x : W ⟶ Y.X)
    (h : x ≫ q.hom = r ≫ E.v) :
    Whole.Carries b (r ≫ E.d) x (run e.symm r x h) := by
  have k : (r ≫ E.d) ≫ B.t = x ≫ q.hom ≫ A.q := by
    rw [Category.assoc r E.d,← E.right,← Category.assoc x,h,Category.assoc r E.v]
  let i := (SFT.pullback_hom (target E) q).lift r x h.symm
  have hh : pullback.lift (r ≫ E.d) x k = i ≫ (toFrame E q).hom := by
    apply pullback.hom_ext
    · change _ = (i ≫ up E.right.symm (SFT.pullback_hom (target E) q)) ≫ _
      rw [pullback.lift_fst,Category.assoc i,pullback.lift_fst,IsPullback.lift_fst_assoc]
    · change _ = (i ≫ up E.right.symm (SFT.pullback_hom (target E) q)) ≫ _
      rw [pullback.lift_snd,Category.assoc i,pullback.lift_snd,IsPullback.lift_snd]
  exact ⟨k,by rw [hh,Category.assoc i,hb]; rfl⟩

include he hb in
theorem frame_forward {W : Scheme.{0}} (r : W ⟶ E.T.Y) (x : W ⟶ Y.X)
    (h : x ≫ q.hom = r ≫ E.u) :
    Whole.Carries b (r ≫ E.d) (run e r x h) x := by
  have z := frame_reverse E e b hb r (run e r x h) (run_target e he r x h)
  rw [inv_run e he] at z
  exact z

variable (Q : PairResolution E) (laws : SchemeLaws Q e he)

include hb sb laws in
theorem frame_pair {W : Scheme.{0}} (w : W ⟶ Q.M.Y) (x : W ⟶ Y.X)
    (h : x ≫ q.hom = w ≫ Q.b.hom ≫ E.v) :
    PairLaw b sb (w ≫ Q.p.hom) x (by
      rw [Category.assoc w Q.p.hom,pair_lift E Q,← Category.assoc x,h,Category.assoc w]) := by
  let r := w ≫ Q.a.hom
  let s := w ≫ Q.b.hom
  let t := w ≫ Q.c.hom
  have hs : x ≫ q.hom = s ≫ E.v := by rw [h,Category.assoc w]
  let y := run e.symm s x hs
  have m : Q.a.hom ≫ E.v = Q.b.hom ≫ E.u := congrArg SFT.Hom.hom Q.triangles.1
  have hy : y ≫ q.hom = r ≫ E.v := by
    refine (run_target e.symm (inv_fst e he) s x hs).trans ?_
    change (w ≫ Q.b.hom) ≫ E.u = _
    rw [Category.assoc w Q.b.hom,← m,Category.assoc w Q.a.hom]
  let z := run e.symm r y hy
  have hz : z ≫ q.hom = r ≫ E.u := run_target e.symm (inv_fst e he) r y hy
  have ef : run e r z hz = y := inv_run e.symm (inv_fst e he) r y hy
  have eg : run e s y (run_target e.symm (inv_fst e he) s x hs) = x :=
    inv_run e.symm (inv_fst e he) s x hs
  have l : Q.c.hom ≫ E.u = Q.a.hom ≫ E.u := congrArg SFT.Hom.hom Q.triangles.2.1
  have ht : z ≫ q.hom = t ≫ E.u := by rw [hz,Category.assoc w Q.c.hom,l,Category.assoc w Q.a.hom]
  have ec : run e t z ht = x := by
    refine (laws.comp w z hz).symm.trans ?_
    simpa only [r,s,ef,show run e (w ≫ Q.a.hom) z hz = y from ef] using eg
  have wa : Q.a.hom ≫ E.d = Q.p.hom ≫ (oneLeg I).hom := congrArg SFT.Hom.hom Q.fst
  have wb : Q.b.hom ≫ E.d = Q.p.hom ≫ (twoLeg I).hom := congrArg SFT.Hom.hom Q.snd
  have wc : Q.c.hom ≫ E.d = Q.p.hom ≫ (mult I).hom := congrArg SFT.Hom.hom Q.mul
  apply pair_of_edges b sb (r := r ≫ E.d) (s := s ≫ E.d) (t := t ≫ E.d)
    (by rw [Category.assoc w Q.a.hom,wa,Category.assoc w Q.p.hom])
    (by rw [Category.assoc w Q.b.hom,wb,Category.assoc w Q.p.hom])
    (by rw [Category.assoc w Q.c.hom,wc,Category.assoc w Q.p.hom])
    (frame_reverse E e b hb s x hs) (frame_reverse E e b hb r y hy)
  have z' := frame_forward E e he b hb t z ht
  rw [ec] at z'
  exact z'

include hb laws in
theorem frame_unit {W : Scheme.{0}} (w : W ⟶ (unitSpace E).X) (x : W ⟶ Y.X)
    (h : x ≫ q.hom = w ≫ (unitArrow E).hom ≫ E.v) :
    eval b (x ≫ (q.hom ≫ A.q) ≫ B.unit) x (by simp) = x := by
  have m : (unitArrow E).hom ≫ E.v = (unitArrow E).hom ≫ E.u :=
    congrArg SFT.Hom.hom (unit_endpoint E)
  have hx : x ≫ q.hom = (w ≫ (unitArrow E).hom) ≫ E.u := by rw [h,m,Category.assoc w]
  have k := frame_forward E e he b hb _ _ hx
  have d : (w ≫ (unitArrow E).hom) ≫ E.d = x ≫ (q.hom ≫ A.q) ≫ B.unit := by
    rw [Category.assoc w (unitArrow E).hom,unit_forget E,Category.assoc q.hom,
      ← Category.assoc x q.hom,h,Category.assoc w]
  rw [laws.unit w x hx,d] at k
  exact k.choose_spec
end Positive.TheoremSix.Isolated.Strict46
