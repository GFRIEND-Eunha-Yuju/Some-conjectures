import PathQuotient
import TransportAdapter
import DescentGroupoid
import PositiveSpreadDiagram

/-!
# The action of the atlas on the finite image of transport

Keep the actual arrows, including inertia. A choice of paths and arrows to
all points gives coordinates, with no continuity required of that choice.
The action itself is continuous in the RET model. Its algebraization is over
the arrow scheme and its cocycle is tested on composable pairs.
-/

noncomputable section
open Q478.Cover Q478.Cover.BoundaryInertia Set Topology
namespace Positive.PathGeneration
open TransportAdapter
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X E R G B : Type} [TopologicalSpace E] [Group G]
    {f : E → X} {s t : R → X} {a : G → E → E} {L : R → E → E} {b : E}
    {π : B → X} {l : R → B → B}

/-- The endpoints of any choice of chains from the base frame. -/
structure Chains (f : E → X) (s : R → X) (L : R → E → E) (b : E) where
  atPt : X → E
  proj : ∀ x, f (atPt x) = x
  reach : ∀ x, Route f s L b (atPt x)

namespace Chains
variable (C C' : Chains f s L b) (D : Deck f a) (he : Equivariant f a s L)
    {q : FiniteImage (D.loopGroup he b)}

def frame (x : X) : {v // Route f s L b v} := ⟨C.atPt x,C.reach x⟩

/-- Close an arbitrary transport whose endpoint is `w`. -/
def close {w : E} (hw : Route f s L b w) (x : X) (hx : f w = x) : D.loopGroup he b :=
  (D.difference_unique he hw (C.reach x) (hx.trans (C.proj x).symm)).exists.choose

theorem close_spec {w : E} (hw : Route f s L b w) (x : X) (hx : f w = x) :
    a (C.close D he hw x hx).val w = C.atPt x :=
  (D.difference_unique he hw (C.reach x) (hx.trans (C.proj x).symm)).exists.choose_spec

def change (x : X) := C'.close D he (C.reach x) x (C.proj x)

theorem change_trans (C'' : Chains f s L b) (x : X) :
    C'.change C'' D he x * C.change C' D he x = C.change C'' D he x := by
  apply Subtype.ext
  apply D.free (C.atPt x)
  dsimp only [change,Subgroup.coe_mul]
  rw [D.mul,C'.close_spec D he,C''.close_spec D he,C''.close_spec D he]

variable (ht : ∀ r v, f v = s r → f (L r v) = t r)

def arrow (r : R) : D.loopGroup he b :=
  C.close D he ((C.reach (s r)).trans (.arrow r _ (C.proj _))) (t r) (ht _ _ (C.proj _))

theorem arrow_spec (r : R) : a (C.arrow D he ht r).val (L r (C.atPt (s r))) = C.atPt (t r) :=
  C.close_spec D he _ _ _

/-- The two changes of chain at the endpoints need not be the same. -/
theorem arrow_change (r : R) :
    C'.arrow D he ht r * C.change C' D he (s r) =
      C.change C' D he (t r) * C.arrow D he ht r := by
  apply Subtype.ext
  apply D.free (L r (C.atPt (s r)))
  dsimp only [change,Subgroup.coe_mul]
  rw [D.mul,← he r _ _ (C.proj _),C'.close_spec D he,C'.arrow_spec D he ht,
    D.mul,C.arrow_spec D he ht,C'.close_spec D he]

variable [TopologicalSpace B] (F : SheetFrame f s a L b q π l)

theorem send_change (x : X) (y : q.carrier) :
    F.send (C.frame x) y = F.send (C'.frame x) (q.map (C.change C' D he x) * y) := by
  apply F.relabel
  change a (C.change C' D he x).val⁻¹ (C'.atPt x) = C.atPt x
  have h : a (C.change C' D he x).val (C.atPt x) = C'.atPt x := C'.close_spec D he _ _ _
  rw [← h,← D.mul,inv_mul_cancel,D.one]

/-- Close the lifted arrow and act on any coordinate by the same finite image. -/
theorem send_arrow (r : R) (y : q.carrier) :
    l r (F.send (C.frame (s r)) y) = F.send (C.frame (t r)) (q.map (C.arrow D he ht r) * y) := by
  let v := C.frame (s r)
  let w : {w // Route f s L b w} := ⟨L r v.val,v.property.trans (.arrow r _ (C.proj _))⟩
  rw [F.arrow r v w (C.proj _) rfl]
  apply F.relabel
  change a (C.arrow D he ht r).val⁻¹ (C.atPt (t r)) = L r (C.atPt (s r))
  rw [← C.arrow_spec D he ht r,← D.mul,inv_mul_cancel,D.one]

end Chains

section Laws
variable [TopologicalSpace R] [TopologicalSpace B]
  {e : X → R} {m : Composition s t} {H : Subgroup G} {q : FiniteImage H}

/-- Transport of the original action laws through a sheet frame. Only the
original covering is assumed to be an action. -/
theorem SheetFrame.action (F : SheetFrame f s a L b q π l) (C : Chains f s L b)
    (h : ActionLaws s t e m f L) (es : ∀ x, s (e x) = x)
    (hc : Continuous (fun z : {z : R × B // s z.1 = π z.2} => l z.val.1 z.val.2)) :
    ActionLaws s t e m π l := by
  have move (r : R) (v : {v // Route f s L b v}) (hv : f v.val = s r) (y : q.carrier) :
      l r (F.send v y) = F.send ⟨L r v.val,v.property.trans (.arrow r _ hv)⟩ y :=
    F.arrow _ _ _ hv rfl _
  refine ⟨hc,?_,?_,?_⟩
  · intro r z hz
    obtain ⟨y,rfl⟩ := (F.unique (C.frame (s r)) z (hz.symm.trans (C.proj _).symm)).exists
    rw [move _ _ (C.proj _),F.proj]
    exact h.target _ _ (C.proj _).symm
  · intro z
    let v := C.frame (π z)
    obtain ⟨y,hy⟩ := (F.unique v z (C.proj _).symm).exists
    have hv : f v.val = π z := C.proj _
    exact (congrArg (l (e (π z))) hy.symm).trans ((F.arrow _ v v
      (hv.trans (es _).symm) (by rw [← hv]; exact h.unit _) y).trans hy)
  · intro p z hz
    let v := C.frame (s p.val.1)
    have hv : f v.val = s p.val.1 := C.proj _
    obtain ⟨y,rfl⟩ := (F.unique v z (hz.symm.trans hv.symm)).exists
    let w : {v // Route f s L b v} := ⟨_,v.property.trans (.arrow p.val.1 v.val hv)⟩
    have hw : f w.val = s p.val.2 := (h.target _ _ hv.symm).trans p.property
    rw [F.arrow _ v w hv rfl,move _ w hw]
    exact (F.arrow _ v _ (hv.trans (m.src p).symm) (h.comp p _ hv.symm).symm _).symm

end Laws

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech

/-- A separated complex atlas of finite type. No extension of the complex
structure to the base of the atlas is needed. -/
structure ComplexAtlas {S : Scheme.{0}} (A : Atlas S) where
  base : A.U ⟶ Sp ℂ
  compat : A.s ≫ base = A.t ≫ base
  objFT : IsSFT base
  arrFT : IsSFT (A.s ≫ base)

variable {S : Scheme.{0}} {A : Atlas S}
namespace ComplexAtlas
variable (J : ComplexAtlas A)

abbrev obj : SchFT ℂ := @SFT.mk _ A.U J.base J.objFT
abbrev arr : SchFT ℂ := @SFT.mk _ A.R (A.s ≫ J.base) J.arrFT
abbrev src : J.arr ⟶ J.obj := ⟨A.s,rfl⟩
abbrev tgt : J.arr ⟶ J.obj := ⟨A.t,J.compat.symm⟩
abbrev unit : J.obj ⟶ J.arr := ⟨A.unit,A.unit_s_assoc J.base⟩
abbrev rev : J.arr ⟶ J.arr := ⟨A.inv,(A.inv_s_assoc J.base).trans J.compat.symm⟩

abbrev source : J.arr.ratPt → J.obj.ratPt := J.src.pt
abbrev target : J.arr.ratPt → J.obj.ratPt := J.tgt.pt
abbrev identityPt : J.obj.ratPt → J.arr.ratPt := J.unit.pt
abbrev inversePt : J.arr.ratPt → J.arr.ratPt := J.rev.pt

/-- Complex points of the scheme-theoretic composition. -/
def product (p : Pairs J.source J.target) : J.arr.ratPt :=
  let h : p.val.1.val.hom ≫ A.t = p.val.2.val.hom ≫ A.s :=
    congrArg (fun x : J.obj.ratPt => x.val.hom) p.property
  ⟨⟨A.join p.val.1.val.hom p.val.2.val.hom h⟩,by
    apply Scheme.pt.ext
    change A.join _ _ h ≫ A.s ≫ J.base = _
    rw [A.join_s_assoc]
    exact congrArg Scheme.pt.hom p.val.1.property⟩

def composition : Composition J.source J.target where
  mul := J.product
  src p := Subtype.ext (Scheme.pt.ext (A.join_s _ _ _))
  tgt p := Subtype.ext (Scheme.pt.ext (A.join_t _ _ _))
  cont := by
    let u : Pairs J.source J.target → (pullback A.t A.s).pt ℂ := fun p =>
      ⟨pullback.lift p.val.1.val.hom p.val.2.val.hom
        (congrArg (fun x : J.obj.ratPt => x.val.hom) p.property)⟩
    have cu : Continuous u := by
      apply (IsPullback.of_hasPullback A.t A.s).isEmbedding_pt.continuous_iff.mpr
      apply Continuous.congr (f := fun p : Pairs J.source J.target => (p.val.1.val,p.val.2.val))
      · exact (continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
          (continuous_subtype_val.comp continuous_subtype_val.snd)
      · intro p
        exact Prod.ext (Scheme.pt.ext (pullback.lift_fst ..).symm)
          (Scheme.pt.ext (pullback.lift_snd ..).symm)
    exact continuous_induced_rng.mpr (A.mul.continuous_pt.comp cu)

@[simp] theorem es (x : J.obj.ratPt) : J.source (J.identityPt x) = x := by
  apply Subtype.ext
  apply Scheme.pt.ext
  change (x.val.hom ≫ A.unit) ≫ A.s = x.val.hom
  simp

@[simp] theorem et (x : J.obj.ratPt) : J.target (J.identityPt x) = x := by
  apply Subtype.ext
  apply Scheme.pt.ext
  change (x.val.hom ≫ A.unit) ≫ A.t = x.val.hom
  simp

@[simp] theorem rs (r : J.arr.ratPt) : J.source (J.inversePt r) = J.target r := by
  apply Subtype.ext
  apply Scheme.pt.ext
  change (r.val.hom ≫ A.inv) ≫ A.s = r.val.hom ≫ A.t
  simp

@[simp] theorem rt (r : J.arr.ratPt) : J.target (J.inversePt r) = J.source r := by
  apply Subtype.ext
  apply Scheme.pt.ext
  change (r.val.hom ≫ A.inv) ≫ A.t = r.val.hom ≫ A.s
  simp

section Families
variable {P : SchFT ℂ}

def join (r u : P ⟶ J.arr) (h : r ≫ J.tgt = u ≫ J.src) : P ⟶ J.arr :=
  ⟨A.join r.hom u.hom (congrArg SFT.Hom.hom h),by
    change A.join _ _ _ ≫ A.s ≫ J.base = _
    rw [A.join_s_assoc]
    exact r.over⟩

theorem join_pt (r u : P ⟶ J.arr) (h : r ≫ J.tgt = u ≫ J.src) (x : P.ratPt) :
    (J.join r u h).pt x = J.composition.mul ⟨(r.pt x,u.pt x),
      show J.tgt.pt (r.pt x) = J.src.pt (u.pt x) by rw [← SFT.pt_comp, ← SFT.pt_comp,h]⟩ := by
  apply Subtype.ext
  apply Scheme.pt.ext
  exact A.pre_join x.val.hom r.hom u.hom _

end Families

/-- The given composition and units are those of the atlas itself. -/
abbrev Laws {Y : Type} [TopologicalSpace Y] (p : Y → J.obj.ratPt)
    (act : J.arr.ratPt → Y → Y) :=
  ActionLaws J.source J.target J.identityPt J.composition p act

section Inverse
variable [GroupoidLaws A] [TopologicalSpace B] {p : B → J.obj.ratPt}
    {act : J.arr.ratPt → B → B} (h : J.Laws p act)

include h in
theorem inverse_left (r : J.arr.ratPt) (z : B) (hz : p z = J.source r) :
    act (J.inversePt r) (act r z) = z := by
  let w : Pairs J.source J.target := ⟨(r,J.inversePt r),(J.rs _).symm⟩
  have e : J.composition.mul w = J.identityPt (J.source r) := by
    apply Subtype.ext
    apply Scheme.pt.ext
    exact (GroupoidLaws.inverse (D := A) r.val.hom).trans (Category.assoc ..).symm
  exact (h.comp w z hz.symm).trans (by rw [e,← hz,h.unit])

include h in
theorem inverse_right (r : J.arr.ratPt) (z : B) (hz : p z = J.target r) :
    act r (act (J.inversePt r) z) = z := by
  let w : Pairs J.source J.target := ⟨(J.inversePt r,r),J.rt _⟩
  have e : J.composition.mul w = J.identityPt (J.target r) := by
    apply Subtype.ext
    apply Scheme.pt.ext
    exact (GroupoidLaws.inverse' (D := A) r.val.hom).trans (Category.assoc ..).symm
  exact (h.comp w z ((J.rs _).trans hz.symm)).trans (by rw [e,← hz,h.unit])

end Inverse

section Algebraic
variable {V : SchFT ℂ} {q : V ⟶ J.obj} [Etale q.hom] [IsSeparated q.hom]
  {act : J.arr.ratPt → V.ratPt → V.ratPt} (h : J.Laws q.pt act)
  {P T : Scheme.{0}}

/-- Evaluate the universal RET arrow on an arbitrary scheme-valued point. -/
def run (r : P ⟶ A.R) (v : P ⟶ V.X) (hv : v ≫ q.hom = r ≫ A.s) : P ⟶ V.X :=
  (SFT.pullback_hom J.src q).lift r v hv.symm ≫ h.arrow.hom

theorem run_target (r : P ⟶ A.R) (v : P ⟶ V.X) (hv : v ≫ q.hom = r ≫ A.s) :
    J.run h r v hv ≫ q.hom = r ≫ A.t := by
  have e : h.arrow.hom ≫ q.hom = (pullback.fst J.src q).hom ≫ A.t :=
    congrArg SFT.Hom.hom (h.lift_spec _ _ pullback.condition.symm).1
  rw [run,Category.assoc,e,← Category.assoc,IsPullback.lift_fst]

theorem pre_run (g : T ⟶ P) (r : P ⟶ A.R) (v : P ⟶ V.X) (hv : v ≫ q.hom = r ≫ A.s) :
    g ≫ J.run h r v hv = J.run h (g ≫ r) (g ≫ v) (by simp only [Category.assoc,hv]) := by
  unfold run
  rw [← Category.assoc]
  congr 1
  apply (SFT.pullback_hom J.src q).hom_ext <;>
    simp only [Category.assoc,IsPullback.lift_fst,IsPullback.lift_snd]

theorem run_lift {W : SchFT ℂ} (r : W ⟶ J.arr) (v : W ⟶ V) (hv : v ≫ q = r ≫ J.src) :
    J.run h r.hom v.hom (congrArg SFT.Hom.hom hv) = (h.lift r v hv).hom := by
  rw [← h.arrow_lift r v hv,SFT.comp_hom,run]
  congr 1
  apply (SFT.pullback_hom J.src q).hom_ext
  · rw [IsPullback.lift_fst,← SFT.comp_hom,pullback.lift_fst]
  · rw [IsPullback.lift_snd,← SFT.comp_hom,pullback.lift_snd]

theorem run_unit (v : P ⟶ V.X) :
    J.run h (v ≫ q.hom ≫ A.unit) v (by simp) = v := by
  have hs : 𝟙 V ≫ q = (q ≫ J.unit) ≫ J.src := by
    apply SFT.Hom.ext
    change 𝟙 V.X ≫ q.hom = (q.hom ≫ A.unit) ≫ A.s
    simp
  have ht : (q ≫ J.unit) ≫ J.tgt = 𝟙 V ≫ q := by
    apply SFT.Hom.ext
    change (q.hom ≫ A.unit) ≫ A.t = 𝟙 V.X ≫ q.hom
    simp
  have e := (J.run_lift h _ _ hs).trans (congrArg SFT.Hom.hom
    (h.lift_unit _ _ hs ht (by intro x; rw [SFT.pt_comp,SFT.pt_id])))
  have k := congrArg (fun f => v ≫ f) e
  simpa only [pre_run,SFT.comp_hom,SFT.id_hom,Category.comp_id] using k

private theorem run_comp_sft {W : SchFT ℂ} (r u : W ⟶ J.arr) (v : W ⟶ V)
    (hv : v ≫ q = r ≫ J.src) (hu : r ≫ J.tgt = u ≫ J.src) :
    J.run h u.hom (J.run h r.hom v.hom (congrArg SFT.Hom.hom hv))
        ((J.run_target h _ _ _).trans (congrArg SFT.Hom.hom hu)) =
      J.run h (A.join r.hom u.hom (congrArg SFT.Hom.hom hu)) v.hom
        ((congrArg SFT.Hom.hom hv).trans (A.join_s _ _ _).symm) := by
  have hs : J.join r u hu ≫ J.src = r ≫ J.src := SFT.Hom.ext (A.join_s ..)
  have ht : J.join r u hu ≫ J.tgt = u ≫ J.tgt := SFT.Hom.ext (A.join_t ..)
  have e := congrArg SFT.Hom.hom (h.lift_comp r u _ v hv hu hs ht (J.join_pt r u hu))
  simp only [← J.run_lift h] at e
  exact e

/-- Apply RET to the universal diagram of a point and two arrows, then
specialize to arbitrary test schemes by the two pullback properties. -/
theorem run_comp (r u : P ⟶ A.R) (v : P ⟶ V.X)
    (hv : v ≫ q.hom = r ≫ A.s) (hu : r ≫ A.t = u ≫ A.s) :
    J.run h u (J.run h r v hv) ((J.run_target h _ _ _).trans hu) =
      J.run h (A.join r u hu) v (hv.trans (A.join_s _ _ _).symm) := by
  let r₀ := pullback.fst J.src q
  let v₀ := pullback.snd J.src q
  let i := pullback.fst (r₀ ≫ J.tgt) J.src
  let j := pullback.snd (r₀ ≫ J.tgt) J.src
  have hv' : (i ≫ v₀) ≫ q = (i ≫ r₀) ≫ J.src := by
    rw [Category.assoc,Category.assoc,show v₀ ≫ q = r₀ ≫ J.src from pullback.condition.symm]
  have hu' : (i ≫ r₀) ≫ J.tgt = j ≫ J.src := by
    rw [Category.assoc]; exact pullback.condition
  let k := (SFT.pullback_hom J.src q).lift r v hv.symm
  have kr : k ≫ r₀.hom = r := IsPullback.lift_fst ..
  have kv : k ≫ v₀.hom = v := IsPullback.lift_snd ..
  let g := (SFT.pullback_hom (r₀ ≫ J.tgt) J.src).lift k u
    (by rw [SFT.comp_hom,← Category.assoc,kr]; exact hu)
  have gi : g ≫ i.hom = k := IsPullback.lift_fst ..
  have gj : g ≫ j.hom = u := IsPullback.lift_snd ..
  have gr : g ≫ (i ≫ r₀).hom = r := by rw [SFT.comp_hom,← Category.assoc,gi,kr]
  have gv : g ≫ (i ≫ v₀).hom = v := by rw [SFT.comp_hom,← Category.assoc,gi,kv]
  have e := congrArg (fun f => g ≫ f) (J.run_comp_sft h _ _ _ hv' hu')
  simpa only [pre_run,A.pre_join,gr,gv,gj] using e

variable [GroupoidLaws A]

theorem run_inverse (r : P ⟶ A.R) (v : P ⟶ V.X) (hv : v ≫ q.hom = r ≫ A.s) :
    J.run h (r ≫ A.inv) (J.run h r v hv) (by rw [J.run_target]; simp) = v := by
  refine (J.run_comp h r (r ≫ A.inv) v hv (by simp)).trans ?_
  have e : r ≫ A.s ≫ A.unit = v ≫ q.hom ≫ A.unit := by rw [← Category.assoc,← hv,Category.assoc]
  simp only [GroupoidLaws.inverse,e,J.run_unit]

theorem run_inverse' (r : P ⟶ A.R) (v : P ⟶ V.X) (hv : v ≫ q.hom = r ≫ A.t) :
    J.run h r (J.run h (r ≫ A.inv) v (by simp [hv])) (by rw [J.run_target]; simp) = v := by
  refine (J.run_comp h (r ≫ A.inv) r v (by simp [hv]) (by simp)).trans ?_
  have e : r ≫ A.t ≫ A.unit = v ≫ q.hom ≫ A.unit := by rw [← Category.assoc,← hv,Category.assoc]
  simp only [GroupoidLaws.inverse',e,J.run_unit]

/-- Descent isomorphism between the two pullbacks, over the arrow scheme. -/
def actionIso : pullback A.s q.hom ≅ pullback A.t q.hom where
  hom := pullback.lift (pullback.fst A.s q.hom)
    (J.run h _ (pullback.snd A.s q.hom) pullback.condition.symm)
    (J.run_target h _ _ _).symm
  inv := pullback.lift (pullback.fst A.t q.hom)
    (J.run h (pullback.fst A.t q.hom ≫ A.inv) (pullback.snd A.t q.hom)
      (by rw [Category.assoc,A.inv_s,pullback.condition]))
    (by rw [J.run_target,Category.assoc,A.inv_t])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · rw [Category.assoc,pullback.lift_snd,pre_run]
      simp only [pullback.lift_fst_assoc,pullback.lift_snd,Category.id_comp,J.run_inverse]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · rw [Category.assoc,pullback.lift_snd,pre_run]
      simp only [pullback.lift_fst,pullback.lift_snd,Category.id_comp]
      exact J.run_inverse' h _ _ pullback.condition.symm

@[reassoc (attr := simp)] theorem actionIso_fst :
    (J.actionIso h).hom ≫ pullback.fst A.t q.hom = pullback.fst A.s q.hom := pullback.lift_fst ..

theorem actionIso_snd : (J.actionIso h).hom ≫ pullback.snd A.t q.hom =
    J.run h _ (pullback.snd A.s q.hom) pullback.condition.symm := pullback.lift_snd ..

omit [GroupoidLaws A] in
include h in
/-- The backwards arrow required by `Positive.HasAction`, over any invariant
base. This uses the given inverse arrow and works without reducedness. -/
theorem hasAction {Y : Scheme.{0}} (g : A.U ⟶ Y) (hg : A.s ≫ g = A.t ≫ g) :
    HasAction A q.hom (q.hom ≫ g) := by
  let r := pullback.fst A.t q.hom
  let v := pullback.snd A.t q.hom
  have hv : v ≫ q.hom = (r ≫ A.inv) ≫ A.s := by
    rw [Category.assoc,A.inv_s]; exact pullback.condition.symm
  have e : J.run h (r ≫ A.inv) v hv ≫ q.hom = r ≫ A.s := by
    rw [J.run_target,Category.assoc,A.inv_t]
  refine ⟨_,?_,e⟩
  rw [← Category.assoc,e,Category.assoc,hg,← Category.assoc]
  exact congrArg (· ≫ g) pullback.condition

end Algebraic

section Models
variable {p : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}

/-- A connected finite étale atlas cover equipped with a single equivariant
sheet frame. All changes of paths use this frame and the same quotient. -/
structure ActionModel (p : E → J.obj.ratPt) (a : G → E → E) (L : J.arr.ratPt → E → E)
    (b : E) {H : Subgroup G} (q : FiniteImage H) where
  V : SchFT ℂ
  cover : V ⟶ J.obj
  act : J.arr.ratPt → V.ratPt → V.ratPt
  fin : IsFinite cover.hom
  etale : Etale cover.hom
  surj : Surjective cover.hom
  covering : IsCoveringMap (cover.pt : V.ratPt → J.obj.ratPt)
  frame : SheetFrame p J.source a L b q cover.pt act
  transitive : ∀ z w, Route (cover.pt : V.ratPt → J.obj.ratPt) J.source act z w
  laws : J.Laws cover.pt act

attribute [instance] ActionModel.fin ActionModel.etale ActionModel.surj

/-- Extract the action on the model supplied by `RetModel`, including its
actual arrow formula. The good cover supplies the needed reachable frames. -/
theorem action_of_ret {H : Subgroup G} {q : FiniteImage H} [TopologicalSpace q.carrier]
    (h : J.Laws p L) (model : RetModel J.src J.tgt p a L b q) :
    Nonempty (J.ActionModel p a L b q) := by
  obtain ⟨n,U,u,F,Z,V,π,d,hU,_,hp,hr,_,_,hfin,het,hs,hd,hcov,⟨W⟩,htrans,hcont,_⟩ := model
  choose i hi using hU.cover
  let C : Chains p J.source L b := ⟨fun x => u (i x) ⟨x,hi x⟩,fun x => hp _ _,fun x => hr _ _⟩
  refine ⟨⟨V,π,_,hfin,het,hs,hcov,W,htrans,W.action C h J.es ?_⟩⟩
  have hd' (z : V.ratPt) : Z.proj (d.symm z) = π.pt z := by rw [← hd,d.apply_symm_apply]
  apply d.continuous.comp
  exact hcont.comp ((continuous_subtype_val.fst.prodMk
    (d.symm.continuous.comp continuous_subtype_val.snd)).subtype_mk
      (fun z => z.property.trans (hd' z.val.2).symm))

/-- Boundary reduction and the actual action use one and the same finite
image. Neither the finite arrow laws nor a choice of lifts is an input. -/
theorem ret_boundary_action [IsAffine A.U]
    {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [TopologicalSpace (M ≃ₗ[ℝ] M)] [DiscreteTopology (M ≃ₗ[ℝ] M)]
    {a : (M ≃ₗ[ℝ] M) → E → E} (D : Deck p a) (he : Equivariant p a J.source L)
    (hn : ∀ x : A.U, IsDomain (A.U.Os x) ∧ IsIntegrallyClosed (A.U.Os x))
    (hf : IsCoveringMap p) (hsurj : Function.Surjective p) (h : J.Laws p L)
    (hsat : ∀ V : Set J.obj.ratPt, IsClopen V → (∀ r, J.source r ∈ V ↔ J.target r ∈ V) →
      V.Nonempty → V = univ) (b : E)
    {C : Type} [Finite C] {k : C → ℕ} (x : C → J.obj.ratPt)
    (γ : (c : C) → Fin (k c) → FundamentalGroup J.obj.ratPt (x c))
    (m : ℕ) (T : Set (D.loopGroup he b)) (hT : T.Finite) :
    ∃ ρ : (c : C) → FundamentalGroup J.obj.ratPt (x c) →* D.loopGroup he b,
      (∀ c, ∃ v : p ⁻¹' {x c}, Route p J.source L b v.val ∧
        ∀ δ, a (ρ c δ).val⁻¹ v.val = (hf.monodromyPerm (x c) δ v).val) ∧
      ∃ q : FiniteImage (D.loopGroup he b), BoundaryReduction (fun c i => ρ c (γ c i)) m T q ∧
        Nonempty (J.ActionModel p a L b q) := by
  have hc : Continuous (fun z : {z : J.arr.ratPt × E // p z.2 = J.source z.1} =>
      L z.val.1 z.val.2) := h.continuous.comp (continuous_subtype_val.subtype_mk
        (fun z => z.property.symm))
  obtain ⟨ρ,hρ,q,hq,hm⟩ := D.ret_boundary_model (src := J.src) (tgt := J.tgt) he hn hf hsurj
    (fun r z hz => h.target r z hz.symm) hc hsat b x γ m T hT
  let : TopologicalSpace q.carrier := ⊥
  let : DiscreteTopology q.carrier := ⟨rfl⟩
  exact ⟨ρ,hρ,q,hq,J.action_of_ret h hm⟩

end Models

section Descent
open Positive.Output
variable {V : SchFT ℂ} {q : V ⟶ J.obj} [Etale q.hom] [IsSeparated q.hom]
  {act : J.arr.ratPt → V.ratPt → V.ratPt} (h : J.Laws q.pt act)
  {X Y Z : Descent A} {P T : Scheme.{0}}

/-- A section on the cover of a presentation, compatible with its Čech arrow. -/
structure Sections (X : Descent A) where
  val : X.V ⟶ V.X
  proj : val ≫ q.hom = X.datum.obj
  matchOn : ∀ {W : Scheme.{0}} (x y : W ⟶ X.V) (u : x ≫ X.p = y ≫ X.p),
    J.run h (X.datum.transport x y u) (x ≫ val) (by simp [proj]) = y ≫ val

/-- Apply the algebraic action after independently lifting a test point to
the two covers. -/
def across (r : CrossIso X.datum Y.datum) (v : J.Sections h X)
    (x : P ⟶ X.V) (y : P ⟶ Y.V) (e : x ≫ X.p = y ≫ Y.p) : P ⟶ V.X :=
  J.run h (r.eval x y e) (x ≫ v.val) (by simp [v.proj])

theorem pre_across (r : CrossIso X.datum Y.datum) (v : J.Sections h X)
    (x : P ⟶ X.V) (y : P ⟶ Y.V) (e : x ≫ X.p = y ≫ Y.p) (k : T ⟶ P) :
    k ≫ J.across h r v x y e = J.across h r v (k ≫ x) (k ≫ y) (by simp [e]) := by
  simp only [across,pre_run,CrossIso.pre_eval,Category.assoc]

/-- Independence of the lift to the source and compatibility with the
transition of the target both follow from the same commuting square. -/
theorem across_change (r : CrossIso X.datum Y.datum) (v : J.Sections h X)
    (x x' : P ⟶ X.V) (y y' : P ⟶ Y.V) (e : x ≫ X.p = y ≫ Y.p)
    (e' : x' ≫ X.p = y' ≫ Y.p) (u : y ≫ Y.p = y' ≫ Y.p) :
    J.run h (Y.datum.transport y y' u) (J.across h r v x y e)
        (by rw [across,J.run_target]; simp) = J.across h r v x' y' e' := by
  have l := e.trans (u.trans e'.symm)
  have d := J.run_comp h (X.datum.transport x x' l) (r.eval x' y' e') (x ≫ v.val)
    (by simp [v.proj]) (by simp)
  have f := J.run_comp h (r.eval x y e) (Y.datum.transport y y' u) (x ≫ v.val)
    (by simp [v.proj]) (by simp)
  simp only [v.matchOn,r.square x x' y y' e e' l] at d
  exact f.trans d.symm

theorem across_same (r : CrossIso X.datum Y.datum) (v : J.Sections h X)
    (x x' : P ⟶ X.V) (y : P ⟶ Y.V) (e : x ≫ X.p = y ≫ Y.p) (e' : x' ≫ X.p = y ≫ Y.p) :
    J.across h r v x y e = J.across h r v x' y e' := by
  have hv : J.across h r v x y e ≫ q.hom = y ≫ Y.datum.obj := by
    rw [across,J.run_target,CrossIso.eval_t]
  have hu : Y.datum.transport y y rfl = J.across h r v x y e ≫ q.hom ≫ A.unit := by
    rw [Datum.transport_refl,← Category.assoc (J.across ..),hv,Category.assoc]
  simpa only [hu,J.run_unit] using J.across_change h r v x x' y y e e' rfl

/-- Test the comparison on every common lift, without choosing either cover
as a refinement of the other. -/
def Compared (r : CrossIso X.datum Y.datum) (v : J.Sections h X) (w : J.Sections h Y) : Prop :=
  ∀ {P : Scheme.{0}} (x : P ⟶ X.V) (y : P ⟶ Y.V) (e : x ≫ X.p = y ≫ Y.p),
    y ≫ w.val = J.across h r v x y e

private theorem sections_ext {v w : J.Sections h X} (hv : v.val = w.val) : v = w := by
  cases v; cases w; cases hv; rfl

/-- Effective descent in the target cover. In particular, a comparison
arrow really does transport a compatible section to a unique section. -/
theorem existsUnique_move (r : CrossIso X.datum Y.datum) (v : J.Sections h X) :
    ∃! w : J.Sections h Y, J.Compared h r v w := by
  let i := pullback.fst X.p Y.p
  let j := pullback.snd X.p Y.p
  have ij : i ≫ X.p = j ≫ Y.p := pullback.condition
  let f := J.across h r v i j ij
  have hf : pullback.fst j j ≫ f = pullback.snd j j ≫ f := by
    unfold f
    rw [pre_across,pre_across]
    simp only [pullback.condition]
    apply J.across_same
  obtain ⟨w,hw,_⟩ := etale_desc_existsUnique j f hf
  have hw' {W : Scheme.{0}} (x : W ⟶ X.V) (y : W ⟶ Y.V) (e : x ≫ X.p = y ≫ Y.p) :
      y ≫ w = J.across h r v x y e := by
    have d := congrArg (fun z => pullback.lift x y e ≫ z) hw
    simpa only [f,i,j,pre_across,pullback.lift_fst,pullback.lift_snd,pullback.lift_snd_assoc] using d
  have hwq : w ≫ q.hom = Y.datum.obj := by
    apply (cancel_epi j).mp
    rw [← Category.assoc,hw' i j ij,across,run_target,CrossIso.eval_t]
  refine ⟨⟨w,hwq,?_⟩,hw',?_⟩
  · intro W y z u
    let k := pullback.fst (y ≫ Y.p) X.p
    let x := pullback.snd (y ≫ Y.p) X.p
    have ky : x ≫ X.p = (k ≫ y) ≫ Y.p := by rw [Category.assoc]; exact pullback.condition.symm
    have kz : (k ≫ y) ≫ Y.p = (k ≫ z) ≫ Y.p := by
      rw [Category.assoc,Category.assoc]; exact congrArg (k ≫ ·) u
    apply (cancel_epi k).mp
    simp only [pre_run,← Category.assoc k y,← Category.assoc k z,Datum.pre_transport,hw' x _ ky,hw' x _ (ky.trans kz)]
    exact J.across_change h r v x x _ _ ky (ky.trans kz) kz
  · intro w' hw''
    apply J.sections_ext h
    apply (cancel_epi j).mp
    exact (hw'' i j ij).trans hw.symm

def move (r : CrossIso X.datum Y.datum) (v : J.Sections h X) : J.Sections h Y :=
  (J.existsUnique_move h r v).exists.choose

theorem move_spec (r : CrossIso X.datum Y.datum) (v : J.Sections h X) :
    J.Compared h r v (J.move h r v) := (J.existsUnique_move h r v).exists.choose_spec

theorem move_refl (v : J.Sections h X) : J.move h (CrossIso.refl X.datum) v = v := by
  apply (J.existsUnique_move h _ v).unique (J.move_spec h _ v)
  intro P x y e
  exact (v.matchOn x y e).symm

variable [GroupoidLaws A]

theorem move_comp (r : CrossIso X.datum Y.datum) (s : CrossIso Y.datum Z.datum)
    (v : J.Sections h X) : J.move h (r.comp s) v = J.move h s (J.move h r v) := by
  apply (J.existsUnique_move h _ v).unique (J.move_spec h _ v)
  intro P x z e
  let k := pullback.fst (x ≫ X.p) Y.p
  let y := pullback.snd (x ≫ X.p) Y.p
  have u : (k ≫ x) ≫ X.p = y ≫ Y.p := by rw [Category.assoc]; exact pullback.condition
  have t : y ≫ Y.p = (k ≫ z) ≫ Z.p := by
    rw [← u,Category.assoc,Category.assoc]; exact congrArg (k ≫ ·) e
  apply (cancel_epi k).mp
  rw [← Category.assoc,(J.move_spec h s _ y _ t),pre_across]
  simp only [across,J.move_spec h r v _ _ u,CrossIso.eval_comp r s _ _ _ u t]
  exact J.run_comp h _ _ _ _ (by simp)

/-- Functor on the existing groupoid of surjective étale presentations.
In particular its values are invariant up to equivalence under change of cover. -/
def sectionsFunctor : Descent A ⥤ Type where
  obj X := J.Sections h X
  map r := TypeCat.ofHom (J.move h r)
  map_id X := by ext v; exact J.move_refl h v
  map_comp r s := by ext v; exact J.move_comp h r s v

end Descent

end ComplexAtlas

section Walks
variable [TopologicalSpace X] [TopologicalSpace B]

/-- Unlike the reachability predicate `Route` on frames, this retains the
actual sequence in the base, to be followed on *both* covers. For a groupoid
the reverse of an arrow is represented by its actual inverse. -/
inductive Walk (s t : R → X) : X → X → Type
  | path {x y} (γ : Path.Homotopic.Quotient x y) : Walk s t x y
  | arrow (r : R) : Walk s t (s r) (t r)
  | comp {x y z} (u : Walk s t x y) (v : Walk s t y z) : Walk s t x z

namespace Walk
variable [TopologicalSpace R] {e : X → R} {m : Composition s t}
    (hf : IsCoveringMap f) (h : ActionLaws s t e m f L) {x y z : X}

def follow : ∀ {x y}, Walk s t x y → f ⁻¹' {x} → f ⁻¹' {y}
  | _,_,.path γ,v => hf.monodromy γ v
  | _,_,.arrow r,v => ⟨L r v.val,h.target _ _ v.property.symm⟩
  | _,_,.comp u w,v => follow w (follow u v)

theorem route (w : Walk s t x y) (v : f ⁻¹' {x}) : Route f s L v.val (w.follow hf h v).val := by
  induction w with
  | path γ =>
    obtain ⟨p⟩ := hf.liftPathQuotient γ v
    exact .path ⟨p⟩
  | arrow r => exact .arrow _ _ v.property
  | comp u w ih ik => exact (ih v).trans (ik _)

variable {H : Subgroup G} {q : FiniteImage H} (F : SheetFrame f s a L b q π l)
    (hπ : IsCoveringMap π) (k : ActionLaws s t e m π l)

/-- Transport on the finite cover is obtained by following the very same
walk on the original frames with one constant sheet coordinate. -/
theorem follow_send (w : Walk s t x y) (v : f ⁻¹' {x}) (hv : Route f s L b v.val) (c : q.carrier) :
    w.follow hπ k (F.fiberEquiv v hv c) =
      F.fiberEquiv (w.follow hf h v) (hv.trans (w.route hf h v)) c := by
  induction w with
  | arrow r => exact Subtype.ext (F.arrow r ⟨v.val,hv⟩
      ⟨L r v.val,hv.trans (.arrow r _ v.property)⟩ v.property rfl c)
  | comp u w ih ik =>
    rw [follow,ih]
    exact ik _ _
  | @path x y γ =>
    obtain ⟨p⟩ := γ
    let z := F.fiberEquiv v hv c
    let u := hf.liftPath p.toContinuousMap v.val (p.source.trans v.property.symm)
    have hu : u 0 = v.val := hf.liftPath_zero ..
    have hr (t : unitInterval) : Route f s L b (u t) := by
      have j := (show Joined (0 : unitInterval) t from
        ⟨⟨⟨fun r => r * t,continuous_id.mul continuous_const⟩,zero_mul _,one_mul _⟩⟩).map u.continuous
      rw [hu] at j
      exact hv.trans (.path j)
    let d (t : unitInterval) : {v // Route f s L b v} := ⟨u t,hr t⟩
    let g : C(unitInterval,B) := ⟨fun t => F.send (d t) c,
      (F.along c).comp (show Continuous d from u.continuous.subtype_mk _)⟩
    have eq : g = hπ.liftPath p.toContinuousMap z.val (p.source.trans z.property.symm) := by
      apply (hπ.eq_liftPath_iff' _).mpr
      exact ⟨funext fun t => (F.proj (d t) c).trans (congrFun (hf.liftPath_lifts _ _ _) t),
        congrArg (fun w => F.send w c) (show d 0 = ⟨v.val,hv⟩ from Subtype.ext hu)⟩
    exact Subtype.ext (congrArg (fun g : C(unitInterval,B) => g 1) eq.symm)

end Walk

namespace Chains
variable [TopologicalSpace R] {e : X → R} {m : Composition s t}
    (C C' : Chains f s L b) (D : Deck f a) (he : Equivariant f a s L)
    (hf : IsCoveringMap f) (h : ActionLaws s t e m f L) {x y z : X}
    {q : FiniteImage (D.loopGroup he b)} (F : SheetFrame f s a L b q π l)
    (hπ : IsCoveringMap π) (k : ActionLaws s t e m π l)

def point (x : X) : f ⁻¹' {x} := ⟨C.atPt x,C.proj x⟩

def label (w : Walk s t x y) : D.loopGroup he b :=
  C.close D he ((C.reach x).trans (w.route hf h (C.point x))) y (w.follow hf h (C.point x)).property

def coords (x : X) : q.carrier ≃ (π ⁻¹' {x}) := F.fiberEquiv (C.point x) (C.reach x)

/-- The closing convention of §4.3 for a walk with arbitrary endpoints. -/
theorem follow_coords (w : Walk s t x y) (c : q.carrier) :
    w.follow hπ k (C.coords D he F x c) = C.coords D he F y (q.map (C.label D he hf h w) * c) := by
  refine (w.follow_send hf h F hπ k (C.point x) (C.reach x) c).trans ?_
  apply Subtype.ext
  apply F.relabel (C.frame y) _ (C.label D he hf h w)
  have hw : a (C.label D he hf h w).val (w.follow hf h (C.point x)).val = C.atPt y :=
    C.close_spec D he _ _ _
  change a (C.label D he hf h w).val⁻¹ (C.atPt y) = _
  rw [← hw,← D.mul,inv_mul_cancel,D.one]

omit [TopologicalSpace X] [TopologicalSpace R] in
theorem coords_change (x : X) (c : q.carrier) :
    C.coords D he F x c = C'.coords D he F x (q.map (C.change C' D he x) * c) :=
  Subtype.ext (C.send_change C' D he F x c)

include F hπ k in
/-- One and the same finite image intertwines the two sets of labels at
all points. The two endpoint changes may differ for an open walk. -/
theorem label_change (w : Walk s t x y) :
    q.map (C'.label D he hf h w) * q.map (C.change C' D he x) =
      q.map (C.change C' D he y) * q.map (C.label D he hf h w) := by
  have e := C.follow_coords D he hf h F hπ k w 1
  rw [C.coords_change C' D he F x,C'.follow_coords D he hf h F hπ k,
    C.coords_change C' D he F y,mul_one,mul_one] at e
  exact (C'.coords D he F y).injective e

include F hπ k in
theorem label_comp (u : Walk s t x y) (w : Walk s t y z) :
    q.map (C.label D he hf h (u.comp w)) = q.map (C.label D he hf h w) * q.map (C.label D he hf h u) := by
  have e := C.follow_coords D he hf h F hπ k (u.comp w) 1
  rw [Walk.follow,C.follow_coords D he hf h F hπ k,C.follow_coords D he hf h F hπ k,
    mul_one,mul_one] at e
  exact (C.coords D he F z).injective e.symm

end Chains
end Walks

section Rechain
variable {C : Type} {k : C → ℕ} {m : ℕ}

/-- The changes of path may be chosen independently on the different
boundary charts. Both torsion orders and lower bounds pass to the new words. -/
theorem BoundaryReduction.conjugate {T : (c : C) → Fin (k c) → G} {U : Set G} {q : FiniteImage G}
    (red : BoundaryReduction T m U q) (g : C → G) :
    BoundaryReduction (fun c i => g c * T c i * (g c)⁻¹) m U q := by
  have hI : PreservesInertia (fun c i => g c * T c i * (g c)⁻¹) m q := by
    intro c t ht
    let w := word (T c) t
    have ew : word (fun i => g c * T c i * (g c)⁻¹) t = MulAut.conj (g c) w :=
      (map_word (MulAut.conj (g c)).toMonoidHom (T c) t).symm
    have eq : q.map (MulAut.conj (g c) w) = MulAut.conj (q.map (g c)) (q.map w) := by
      simp only [MulAut.conj_apply,map_mul,map_inv]
    rw [ew]
    change InertiaBound q m (MulAut.conj (g c) w)
    simpa only [InertiaBound,← orderOf_ne_zero_iff,eq,MulEquiv.orderOf_eq] using
      (show InertiaBound q m w from red.inertia c t ht)
  exact ⟨red.normal,red.index,hI,hI.separates,red.distinguish,red.stabilizer⟩

variable [TopologicalSpace X] (D : Deck f a) (he : Equivariant f a s L)

/-- Recompute the boundary homomorphisms using arbitrary reachable frames,
keeping the reduction and hence the entire algebraic action fixed. -/
theorem BoundaryReduction.rechain {q : FiniteImage (D.loopGroup he b)}
    {U : Set (D.loopGroup he b)} {x : C → X}
    {γ : (c : C) → Fin (k c) → FundamentalGroup X (x c)}
    {ρ : (c : C) → FundamentalGroup X (x c) →* D.loopGroup he b}
    (red : BoundaryReduction (fun c i => ρ c (γ c i)) m U q)
    (hf : IsCoveringMap f) (hsurj : Function.Surjective f)
    (hρ : ∀ c, ∃ v : f ⁻¹' {x c}, Route f s L b v.val ∧
      ∀ δ, a (ρ c δ).val⁻¹ v.val = (hf.monodromyPerm (x c) δ v).val)
    (w : ∀ c, f ⁻¹' {x c}) (hw : ∀ c, Route f s L b (w c).val) :
    ∃ τ : (c : C) → FundamentalGroup X (x c) →* D.loopGroup he b,
      (∀ c δ, a (τ c δ).val⁻¹ (w c).val = (hf.monodromyPerm (x c) δ (w c)).val) ∧
      BoundaryReduction (fun c i => τ c (γ c i)) m U q := by
  have aux {z : X} (v : f ⁻¹' {z}) (hv : Route f s L b v.val) :
      ∃ τ : FundamentalGroup X z →* D.loopGroup he b,
        ∀ δ, a (τ δ).val⁻¹ v.val = (hf.monodromyPerm z δ v).val := by
    rcases v with ⟨v,hv'⟩
    change f v = z at hv'
    subst z
    exact D.close_monodromy he hf hsurj hv
  choose τ hτ using fun c => aux (w c) (hw c)
  choose v hv hρ' using hρ
  choose g _ hg using fun c => D.change_chain he hf (v c) (w c) (hv c) (hw c) (ρ c) (τ c) (hρ' c) (hτ c)
  refine ⟨τ,hτ,?_⟩
  simp only [hg]
  exact red.conjugate g

end Rechain
