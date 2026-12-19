import GeometricEnumeration
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.AlgebraicGeometry.Sites.Etale

/-!
# Comparing a presented étale stack with its Čech groupoid

We work with a target pseudofunctor on the big étale site over `S`. Its atlas is
specified locally by an object on the chart, the representation of its arrows,
and the existence of étale local lifts. All descent takes place in the given stack.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite Bicategory Bridge434.Cech
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Positive.Output.Descent
namespace Positive.Output.AtlasComparison
noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe v u
section Main
variable {S : Scheme.{0}}

set_option linter.checkUnivs false in
abbrev Target (S : Scheme.{0}) := LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, u}
abbrev Value (F : Target S) (X : Over S) := F.obj (.mk (op X))
abbrev res (F : Target S) {X Y : Over S} (f : X ⟶ Y) := (F.map f.op.toLoc).toFunctor

variable {F : Target S} {T U V W Z : Over S}

/-- Restriction along a singleton étale cover has effective descent in the given stack. -/
theorem stackCover (F : Target S) [F.IsStack (Scheme.etaleTopology.over S)]
    (p : V ⟶ T) [Etale p.left] [Surjective p.left] :
    (F.toDescentData (fun _ : Unit ↦ p)).IsEquivalence := by
  apply F.isEquivalence_toDescentData (J := Scheme.etaleTopology.over S)
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.ofArrows_mem_precoverage_iff]
  exact ⟨fun x ↦ ⟨(), p.left.surjective x⟩, fun _ ↦ inferInstance⟩

section Pull
variable {U₁ U₂ U₃ : Over S} {M₁ : Value F U₁} {M₂ : Value F U₂} {M₃ : Value F U₃}
  {x : V ⟶ U₁} {y : V ⟶ U₂} {z : V ⟶ U₃}

theorem pull_comp (a : (res F x).obj M₁ ⟶ (res F y).obj M₂)
    (b : (res F y).obj M₂ ⟶ (res F z).obj M₃) (j : W ⟶ V)
    (x' : W ⟶ U₁) (y' : W ⟶ U₂) (z' : W ⟶ U₃)
    (hx : j ≫ x = x') (hy : j ≫ y = y') (hz : j ≫ z = z') :
    pullHom (a ≫ b) j x' z' hx hz =
      pullHom a j x' y' hx hy ≫ pullHom b j y' z' hy hz := by
  simp [pullHom]

theorem pull_res {N : Value F U₁} (a : M₁ ⟶ N) (j : W ⟶ V)
    (x' : W ⟶ U₁) (hx : j ≫ x = x') :
    pullHom ((res F x).map a) j x' x' hx hx = (res F x').map a := by
  dsimp [pullHom, res]
  rw [← F.mapComp'_hom_naturality_assoc]
  simp

def pullIso (a : (res F x).obj M₁ ≅ (res F y).obj M₂) (j : W ⟶ V)
    (x' : W ⟶ U₁) (y' : W ⟶ U₂) (hx : j ≫ x = x') (hy : j ≫ y = y') :
    (res F x').obj M₁ ≅ (res F y').obj M₂ where
  hom := pullHom a.hom j x' y' hx hy
  inv := pullHom a.inv j y' x' hy hx
  hom_inv_id := by rw [← pull_comp, a.hom_inv_id]; simp [pullHom]
  inv_hom_id := by rw [← pull_comp, a.inv_hom_id]; simp [pullHom]

end Pull

section Glue
variable [F.IsStack (Scheme.etaleTopology.over S)] {p : V ⟶ T}
  [Etale p.left] [Surjective p.left] {M N : Value F T}

/-- Hom descent written with the compositors absorbed into `pullHom`. -/
theorem descendHom (a : (res F p).obj M ⟶ (res F p).obj N)
    (ha : ∀ {W : Over S} (q : W ⟶ T) (x y : W ⟶ V) (hx : x ≫ p = q) (hy : y ≫ p = q),
      pullHom a x q q hx hx = pullHom a y q q hy hy) :
    ∃! f : M ⟶ N, (res F p).map f = a := by
  let := stackCover F p
  let R := F.toDescentData (fun _ : Unit ↦ p)
  let r : R.obj M ⟶ R.obj N := {
    hom := fun _ ↦ a
    comm := by
      intro W q _ _ x y hx hy
      dsimp [R, Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj]
      rw [map_eq_pullHom a x q q hx hx, map_eq_pullHom a y q q hy hy, ha q x y hx hy]
      simp }
  refine ⟨R.preimage r, ?_, ?_⟩
  · exact congrArg (fun h : R.obj M ⟶ R.obj N ↦ h.hom ()) (R.map_preimage r)
  · intro f hf
    apply R.map_injective
    rw [R.map_preimage]
    exact Pseudofunctor.DescentData.hom_ext (fun _ ↦ hf)

theorem res_injective (p : V ⟶ T) [Etale p.left] [Surjective p.left]
    {f g : M ⟶ N} (h : (res F p).map f = (res F p).map g) : f = g := by
  let := stackCover F p
  apply (F.toDescentData (fun _ : Unit ↦ p)).map_injective
  exact Pseudofunctor.DescentData.hom_ext (fun _ ↦ h)

end Glue

/-- A cocycle with both endpoints written as single pullbacks of the atlas object. -/
structure Transition (A : Value F U) (p : V ⟶ T) (u : V ⟶ U) where
  hom {W : Over S} (q : W ⟶ T) (x y : W ⟶ V) (_ : x ≫ p = q) (_ : y ≫ p = q) :
    (res F (x ≫ u)).obj A ⟶ (res F (y ≫ u)).obj A
  pre {W Z : Over S} (j : Z ⟶ W) (q : W ⟶ T) (q' : Z ⟶ T) (hq : j ≫ q = q')
    (x y : W ⟶ V) (hx : x ≫ p = q) (hy : y ≫ p = q) :
    pullHom (hom q x y hx hy) j ((j ≫ x) ≫ u) ((j ≫ y) ≫ u)
      (Category.assoc ..).symm (Category.assoc ..).symm =
      hom q' (j ≫ x) (j ≫ y) (by rw [Category.assoc, hx, hq]) (by rw [Category.assoc, hy, hq])
  self {W : Over S} (q : W ⟶ T) (x : W ⟶ V) (hx : x ≫ p = q) : hom q x x hx hx = 𝟙 _
  comp {W : Over S} (q : W ⟶ T) (x y z : W ⟶ V)
    (hx : x ≫ p = q) (hy : y ≫ p = q) (hz : z ≫ p = q) :
    hom q x y hx hy ≫ hom q y z hy hz = hom q x z hx hz

namespace Transition
variable {A : Value F U} {p : V ⟶ T} {u : V ⟶ U} (d : Transition A p u)

/-- Restore the iterated restrictions to obtain Mathlib descent data. -/
def datum : F.DescentData (fun _ : Unit ↦ p) where
  obj _ := (res F u).obj A
  hom W q _ _ x y hx hy :=
    (F.mapComp' u.op.toLoc x.op.toLoc (x ≫ u).op.toLoc rfl).inv.toNatTrans.app _ ≫
    d.hom q x y hx hy ≫
    (F.mapComp' u.op.toLoc y.op.toLoc (y ≫ u).op.toLoc rfl).hom.toNatTrans.app _
  pullHom_hom Z W j q q' hq _ _ x y hx hy x' y' h₁ h₂ := by
    subst x' y'
    rw [← d.pre j q q' hq x y hx hy]
    dsimp [pullHom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app_assoc _ _ _ _ _ _ _ _ (by cat_disch),
      F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app _ _ _ _ _ _ _ _ (by cat_disch)]
  hom_self W q _ x hx := by simp [d.self, res]
  hom_comp W q _ _ _ x y z hx hy hz := by
    simp [reassoc_of% d.comp q x y z hx hy hz]

/-- The local identification obtained by effectivity realizes the prescribed cocycle. -/
theorem effective [F.IsStack (Scheme.etaleTopology.over S)] [Etale p.left] [Surjective p.left] :
    ∃ (X : Value F T) (e : (res F u).obj A ≅ (res F p).obj X),
      ∀ {W : Over S} (q : W ⟶ T) (x y : W ⟶ V) (hx : x ≫ p = q) (hy : y ≫ p = q),
        pullHom e.hom x (x ≫ u) q rfl hx ≫ pullHom e.inv y q (y ≫ u) hy rfl =
          d.hom q x y hx hy := by
  let := stackCover F p
  let R := F.toDescentData (fun _ : Unit ↦ p)
  let X := R.objPreimage d.datum
  let i : R.obj X ≅ d.datum := R.objObjPreimageIso d.datum
  let e : (res F u).obj A ≅ (res F p).obj X :=
    ⟨i.inv.hom (), i.hom.hom (),
      congrArg (fun h : d.datum ⟶ d.datum ↦ h.hom ()) i.inv_hom_id,
      congrArg (fun h : R.obj X ⟶ R.obj X ↦ h.hom ()) i.hom_inv_id⟩
  refine ⟨X, e, ?_⟩
  intro W q x y hx hy
  have h := i.inv.comm q (i₁ := ()) (i₂ := ()) x y hx hy
  dsimp [R, Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj, datum] at h
  change (pullIso e x (x ≫ u) q rfl hx).hom ≫ (pullIso e y (y ≫ u) q rfl hy).inv = _
  rw [Iso.comp_inv_eq]
  dsimp [pullIso, pullHom, e]
  rw [← cancel_mono ((F.mapComp' p.op.toLoc y.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app X)]
  simp [h, Category.assoc]

end Transition

variable {D : Atlas S} {H : Atlas T.left}

/-- Local presentation of the stack. The object `A` lives over the chart itself.
The equivalences on pairs of points express that the given arrow scheme represents
isomorphisms. Local surjectivity only asks for a lift on some étale cover. -/
structure Presentation (F : Target S) (D : Atlas S) where
  A : Value F (Over.mk D.p)
  code {W : Over S} (x y : W ⟶ Over.mk D.p) :
    ((res F x).obj A ⟶ (res F y).obj A) ≃
      {r : W.left ⟶ D.R // r ≫ D.s = x.left ∧ r ≫ D.t = y.left}
  unit {W : Over S} (x : W ⟶ Over.mk D.p) : (code x x (𝟙 _)).val = x.left ≫ D.unit
  comp {W : Over S} (x y z : W ⟶ Over.mk D.p)
    (a : (res F x).obj A ⟶ (res F y).obj A) (b : (res F y).obj A ⟶ (res F z).obj A) :
    (code x z (a ≫ b)).val = D.join (code x y a).val (code y z b).val
      ((code x y a).property.2.trans (code y z b).property.1.symm)
  pre {W Z : Over S} (x y : W ⟶ Over.mk D.p) (a : (res F x).obj A ⟶ (res F y).obj A)
    (j : Z ⟶ W) (x' y' : Z ⟶ Over.mk D.p) (hx : j ≫ x = x') (hy : j ≫ y = y') :
    (code x' y' (pullHom a j x' y' hx hy)).val = j.left ≫ (code x y a).val
  localLift {T : Over S} (X : Value F T) :
    ∃ (V : Over S) (p : V ⟶ T) (_ : Etale p.left) (_ : Surjective p.left)
      (x : V ⟶ Over.mk D.p), Nonempty ((res F x).obj A ≅ (res F p).obj X)

/-- The two cartesian squares for a chart and its arrow scheme. This allows us to
use the same local presentation on the base and on its actual geometric pullback. -/
structure Projection (D : Atlas S) (T : Over S) (H : Atlas T.left) where
  u : H.U ⟶ D.U
  r : H.R ⟶ D.R
  base_eq : u ≫ D.p = H.p ≫ T.hom
  src : H.s ≫ u = r ≫ D.s
  tgt : H.t ≫ u = r ≫ D.t
  unit : H.unit ≫ r = u ≫ D.unit
  join {W : Scheme.{0}} (a b : W ⟶ H.R) (h : a ≫ H.t = b ≫ H.s) :
    H.join a b h ≫ r = D.join (a ≫ r) (b ≫ r)
      (by rw [Category.assoc, Category.assoc, ← src, ← tgt, ← Category.assoc, h, Category.assoc])
  liftObj {W : Scheme.{0}} (q : W ⟶ T.left) (x : W ⟶ D.U) (h : q ≫ T.hom = x ≫ D.p) :
    ∃ y : W ⟶ H.U, y ≫ H.p = q ∧ y ≫ u = x
  liftHom {W : Scheme.{0}} (x y : W ⟶ H.U) (h : x ≫ H.p = y ≫ H.p)
    (a : W ⟶ D.R) (hs : a ≫ D.s = x ≫ u) (ht : a ≫ D.t = y ≫ u) :
    ∃ b : W ⟶ H.R, b ≫ H.s = x ∧ b ≫ H.t = y ∧ b ≫ r = a
  ext {W : Scheme.{0}} {a b : W ⟶ H.R} : a ≫ H.s = b ≫ H.s → a ≫ r = b ≫ r → a = b

namespace Projection
open Bridge434.Cech.BaseChange

def original (D : Atlas S) : Projection D (Over.mk (𝟙 S)) D where
  u := 𝟙 _
  r := 𝟙 _
  base_eq := by simp
  src := by simp
  tgt := by simp
  unit := by simp
  join a b h := by simp
  liftObj q x h := ⟨x, by simpa using h.symm, by simp⟩
  liftHom x y h a hs ht := ⟨a, by simpa using hs, by simpa using ht, by simp⟩
  ext h e := by simpa using e

def fibre (D : Atlas S) {B : Scheme.{0}} (b : B ⟶ S) :
    Projection D (Over.mk b) (D.baseChange b) where
  u := uMap b D
  r := rMap b D
  base_eq := pullback.condition.symm
  src := s_map b D
  tgt := t_map b D
  unit := unit_map b D
  join := join_map b D
  liftObj q x h := ⟨pullback.lift q x h, pullback.lift_fst .., pullback.lift_snd ..⟩
  liftHom x y h a hs ht := by
    have hk : (x ≫ (D.baseChange b).p) ≫ b = a ≫ D.s ≫ D.p := by
      rw [← Category.assoc a, hs, Category.assoc, Category.assoc]
      exact congrArg (x ≫ ·) pullback.condition
    let z : _ ⟶ (D.baseChange b).R := pullback.lift _ _ hk
    have hz : z ≫ rMap b D = a := pullback.lift_snd ..
    have hb : z ≫ rBase b D = x ≫ (D.baseChange b).p := pullback.lift_fst ..
    refine ⟨z, obj_ext b D ?_ ?_, obj_ext b D ?_ ?_, hz⟩
    · rw [Category.assoc, s_base, hb]
    · rw [Category.assoc, s_map, ← Category.assoc, hz, hs]
    · rw [Category.assoc, t_base, hb, h]
    · rw [Category.assoc, t_map, ← Category.assoc, hz, ht]
  ext h e := arrow_ext b D (by rw [← s_base, ← Category.assoc, h, Category.assoc]) e

end Projection

/-- Regard the domain of a map of schemes as a test scheme over `S`. -/
abbrev dom (T : Over S) {B : Scheme.{0}} (p : B ⟶ T.left) : Over S := Over.mk (p ≫ T.hom)
abbrev leg (T : Over S) {B : Scheme.{0}} (p : B ⟶ T.left) : dom T p ⟶ T := Over.homMk p rfl

def liftLeg {B : Scheme.{0}} {p : B ⟶ T.left} (q : W ⟶ T)
    (x : W.left ⟶ B) (h : x ≫ p = q.left) : W ⟶ dom T p :=
  Over.homMk x (by change x ≫ p ≫ T.hom = _; rw [← Category.assoc, h, Over.w])

theorem liftLeg_comp {B : Scheme.{0}} {p : B ⟶ T.left} (q : W ⟶ T)
    (x : W.left ⟶ B) (h : x ≫ p = q.left) : liftLeg q x h ≫ leg T p = q := Over.OverMorphism.ext h

variable (M : Presentation F D) (π : Projection D T H)

def point {B : Scheme.{0}} {p : B ⟶ T.left} (x : B ⟶ H.U) (h : x ≫ H.p = p) :
    dom T p ⟶ Over.mk D.p := Over.homMk (x ≫ π.u) (by
  simp only [Over.mk_left, Over.mk_hom, dom, Category.assoc, π.base_eq, ← h])

/-- A lift to the chart, without any descent arrow. -/
structure Local (X : Value F T) where
  V : Scheme.{0}
  p : V ⟶ T.left
  [et : Etale p]
  [surj : Surjective p]
  u : V ⟶ H.U
  h : u ≫ H.p = p
  e : (res F (point π u h)).obj M.A ≅ (res F (leg T p)).obj X

attribute [instance] Local.et Local.surj

theorem hasLocal (X : Value F T) : Nonempty (Local M π X) := by
  obtain ⟨V, p, he, hs, x, ⟨i⟩⟩ := M.localLift X
  obtain ⟨u, hu, hu'⟩ := π.liftObj p.left x.left ((Over.w p).trans (Over.w x).symm)
  let k : dom T p.left ⟶ V := Over.homMk (𝟙 V.left) ((Category.id_comp V.hom).trans (Over.w p).symm)
  refine ⟨⟨V.left, p.left, u, hu, pullIso i k _ _ ?_ ?_⟩⟩
  · exact Over.OverMorphism.ext ((Category.id_comp _).trans hu'.symm)
  · exact Over.OverMorphism.ext (Category.id_comp _)

namespace Local
variable {M π} {X Y Z₀ : Value F T} (L : Local M π X) (N : Local M π Y) (O : Local M π Z₀)

abbrev pt := point π L.u L.h
abbrev pr := leg T L.p

def atLift (q : W ⟶ T) (x : W ⟶ dom T L.p) (h : x ≫ L.pr = q) :
    (res F (x ≫ L.pt)).obj M.A ≅ (res F q).obj X := pullIso L.e x _ _ rfl h

/-- The arrow representing a global morphism, evaluated between two arbitrary lifts. -/
def value (f : X ⟶ Y) (q : W ⟶ T) (x : W ⟶ dom T L.p) (y : W ⟶ dom T N.p)
    (hx : x ≫ L.pr = q) (hy : y ≫ N.pr = q) : W.left ⟶ D.R :=
  (M.code (x ≫ L.pt) (y ≫ N.pt)
    ((L.atLift q x hx).hom ≫ (res F q).map f ≫ (N.atLift q y hy).inv)).val

theorem pre_value (f : X ⟶ Y) (q : W ⟶ T) (x : W ⟶ dom T L.p) (y : W ⟶ dom T N.p)
    (hx : x ≫ L.pr = q) (hy : y ≫ N.pr = q) (j : Z ⟶ W) (q' : Z ⟶ T)
    (x' : Z ⟶ dom T L.p) (y' : Z ⟶ dom T N.p) (hq : j ≫ q = q')
    (ex : j ≫ x = x') (ey : j ≫ y = y') : j.left ≫ L.value N f q x y hx hy =
      L.value N f q' x' y' (by rw [← ex, Category.assoc, hx, hq])
        (by rw [← ey, Category.assoc, hy, hq]) := by
  subst x' y'
  unfold value
  rw [← M.pre _ _ _ j ((j ≫ x) ≫ L.pt) ((j ≫ y) ≫ N.pt)
      (Category.assoc ..).symm (Category.assoc ..).symm,
    pull_comp _ _ _ _ q' _ _ hq _, pull_comp _ _ _ _ q' _ _ hq _, pull_res]
  simp only [atLift, pullIso, pullHom_pullHom]

theorem value_comp (f : X ⟶ Y) (g : Y ⟶ Z₀) (q : W ⟶ T)
    (x : W ⟶ dom T L.p) (y : W ⟶ dom T N.p) (z : W ⟶ dom T O.p)
    (hx : x ≫ L.pr = q) (hy : y ≫ N.pr = q) (hz : z ≫ O.pr = q)
    (h : L.value N f q x y hx hy ≫ D.t = N.value O g q y z hy hz ≫ D.s) :
    D.join (L.value N f q x y hx hy) (N.value O g q y z hy hz) h =
      L.value O (f ≫ g) q x z hx hz := by
  unfold value
  rw [← M.comp]
  simp

/-- At the common cover the representing scheme arrow lifts to the actual fibre. -/
abbrev ov := pullback.fst L.p N.p ≫ L.p
abbrev first := liftLeg (leg T (L.ov N)) (pullback.fst L.p N.p) (p := L.p) rfl
abbrev second := liftLeg (leg T (L.ov N)) (pullback.snd L.p N.p) (p := N.p)
  pullback.condition.symm

theorem first_pr : L.first N ≫ L.pr = leg T (L.ov N) := Over.OverMorphism.ext rfl
theorem second_pr : L.second N ≫ N.pr = leg T (L.ov N) := Over.OverMorphism.ext pullback.condition.symm

theorem exists_arrow (f : X ⟶ Y) : ∃ a : pullback L.p N.p ⟶ H.R,
    a ≫ H.s = pullback.fst L.p N.p ≫ L.u ∧ a ≫ H.t = pullback.snd L.p N.p ≫ N.u ∧
    a ≫ π.r = L.value N f (leg T (L.ov N)) (L.first N) (L.second N) (L.first_pr N) (L.second_pr N) := by
  apply π.liftHom
  · rw [Category.assoc, Category.assoc, L.h, N.h, pullback.condition]
  · exact (M.code _ _ ((L.atLift _ _ (L.first_pr N)).hom ≫
      (res F _).map f ≫ (N.atLift _ _ (L.second_pr N)).inv)).property.1.trans
        (Category.assoc _ L.u π.u).symm
  · exact (M.code _ _ ((L.atLift _ _ (L.first_pr N)).hom ≫
      (res F _).map f ≫ (N.atLift _ _ (L.second_pr N)).inv)).property.2.trans
        (Category.assoc _ N.u π.u).symm

def arrow (f : X ⟶ Y) := (L.exists_arrow N f).choose

@[simp] theorem arrow_s (f : X ⟶ Y) : L.arrow N f ≫ H.s = pullback.fst L.p N.p ≫ L.u :=
  (L.exists_arrow N f).choose_spec.1
@[simp] theorem arrow_t (f : X ⟶ Y) : L.arrow N f ≫ H.t = pullback.snd L.p N.p ≫ N.u :=
  (L.exists_arrow N f).choose_spec.2.1

theorem arrow_value (f : X ⟶ Y) (q : W ⟶ T) (x : W ⟶ dom T L.p) (y : W ⟶ dom T N.p)
    (hx : x ≫ L.pr = q) (hy : y ≫ N.pr = q) (i : W.left ⟶ pullback L.p N.p)
    (hi : i ≫ pullback.fst L.p N.p = x.left) (hj : i ≫ pullback.snd L.p N.p = y.left) :
    i ≫ L.arrow N f ≫ π.r = L.value N f q x y hx hy := by
  have hu : i ≫ L.ov N = q.left := by
    rw [ov, ← Category.assoc, hi]; exact congrArg Over.Hom.left hx
  rw [show L.arrow N f ≫ π.r = _ from (L.exists_arrow N f).choose_spec.2.2]
  exact L.pre_value N f _ (L.first N) (L.second N) (L.first_pr N) (L.second_pr N) (liftLeg q i hu) q x y (liftLeg_comp q i hu)
    (Over.OverMorphism.ext hi) (Over.OverMorphism.ext hj)

/-- Multiplication holds over any three compatible points, even on different covers. -/
theorem arrow_comp (f : X ⟶ Y) (g : Y ⟶ Z₀) {B : Scheme.{0}}
    (i : B ⟶ pullback L.p N.p) (j : B ⟶ pullback N.p O.p) (k : B ⟶ pullback L.p O.p)
    (hx : i ≫ pullback.fst L.p N.p = k ≫ pullback.fst L.p O.p)
    (hy : i ≫ pullback.snd L.p N.p = j ≫ pullback.fst N.p O.p)
    (hz : j ≫ pullback.snd N.p O.p = k ≫ pullback.snd L.p O.p)
    (h : (i ≫ L.arrow N f) ≫ H.t = (j ≫ N.arrow O g) ≫ H.s) :
    H.join (i ≫ L.arrow N f) (j ≫ N.arrow O g) h = k ≫ L.arrow O (f ≫ g) := by
  apply π.ext
  · simp only [Atlas.join_s, Category.assoc, arrow_s, ← reassoc_of% hx]
  let q := leg T (k ≫ L.ov O)
  let x := liftLeg q (k ≫ pullback.fst L.p O.p) (p := L.p) (Category.assoc ..)
  let y := liftLeg q (i ≫ pullback.snd L.p N.p) (p := N.p) (by
    change _ = k ≫ pullback.fst L.p O.p ≫ L.p
    rw [Category.assoc, ← pullback.condition, reassoc_of% hx])
  let z := liftLeg q (k ≫ pullback.snd L.p O.p) (p := O.p) (by
    rw [Category.assoc, ← pullback.condition]; rfl)
  have ex : x ≫ L.pr = q := liftLeg_comp ..
  have ey : y ≫ N.pr = q := liftLeg_comp ..
  have ez : z ≫ O.pr = q := liftLeg_comp ..
  simp only [π.join, Category.assoc, L.arrow_value N f q x y ex ey i hx rfl,
    N.arrow_value O g q y z ey ez j hy.symm hz, L.arrow_value O (f ≫ g) q x z ex ez k rfl rfl]
  exact L.value_comp N O f g q x y z ex ey ez _

def datum : Datum H L.p where
  obj := L.u
  «over» := L.h
  arrow := L.arrow L (𝟙 X)
  source := L.arrow_s L _
  target := L.arrow_t L _
  identity := by
    apply π.ext
    · rw [Category.assoc, arrow_s, ← Category.assoc, show diag L.p ≫ pullback.fst L.p L.p = _ from diag_p1 _, Category.id_comp, Category.assoc, Atlas.unit_s, Category.comp_id]
    rw [Category.assoc, L.arrow_value L (𝟙 X) L.pr (𝟙 _) (𝟙 _) (Category.id_comp _)
      (Category.id_comp _) _ (diag_p1 _) (diag_p2 _)]
    unfold value
    rw [(res F L.pr).map_id, Category.id_comp (L.atLift L.pr (𝟙 _) (Category.id_comp _)).inv, Iso.hom_inv_id, M.unit, Category.id_comp,
      Category.assoc, π.unit]
    exact Category.assoc _ _ _
  cocycle := by
    refine (L.arrow_comp L L (𝟙 X) (𝟙 X) (p12 _) (p23 _) (p13 _) (p13_p1 _).symm
      (p23_p1 _).symm ((p23_p2 _).trans (p13_p2 _).symm) _).trans ?_
    rw [Category.id_comp]

def obj : Descent H := ⟨L.V, L.p, L.datum⟩

theorem transport_value (q : W ⟶ T) (x y : W ⟶ dom T L.p) (hx : x ≫ L.pr = q)
    (hy : y ≫ L.pr = q) (h : x.left ≫ L.p = y.left ≫ L.p) :
    L.datum.transport x.left y.left h ≫ π.r =
      (M.code _ _ ((L.atLift q x hx).hom ≫ (L.atLift q y hy).inv)).val := by
  have e := L.arrow_value L (𝟙 X) q x y hx hy (pullback.lift _ _ h)
    (pullback.lift_fst ..) (pullback.lift_snd ..)
  rw [Datum.transport, Category.assoc]
  unfold value at e
  rw [(res F q).map_id, Category.id_comp] at e
  exact e

def cross (f : X ⟶ Y) : CrossIso L.datum N.datum where
  arrow := L.arrow N f
  source := L.arrow_s N f
  target := L.arrow_t N f
  natural i j h := by
    let x := pullback.fst L.p N.p
    let y := pullback.snd L.p N.p
    let u := pullback.lift (i ≫ x) (j ≫ y) (show (i ≫ x) ≫ L.p = (j ≫ y) ≫ N.p by
      rw [Category.assoc, Category.assoc, h, pullback.condition])
    unfold CrossSquare CrossLeft CrossRight Datum.transport
    refine Eq.trans (L.arrow_comp L N (𝟙 _) f _ j u ((pullback.lift_fst ..).trans
      (pullback.lift_fst ..).symm) (pullback.lift_snd ..) (pullback.lift_snd ..).symm _) ?_
    refine Eq.trans ?_ (L.arrow_comp N N f (𝟙 _) i _ u (pullback.lift_fst ..).symm
      (pullback.lift_fst ..).symm ((pullback.lift_snd ..).trans (pullback.lift_snd ..).symm) _).symm
    rw [Category.id_comp, Category.comp_id]

theorem cross_comp [GroupoidLaws H] (f : X ⟶ Y) (g : Y ⟶ Z₀) :
    L.cross O (f ≫ g) = (L.cross N f).comp (N.cross O g) := by
  apply CrossIso.eval_ext_of_lift N.p
  intro B x y z h k
  rw [CrossIso.eval_comp _ _ x y z h k]
  exact (L.arrow_comp N O f g (pullback.lift _ _ h) (pullback.lift _ _ k)
    (pullback.lift _ _ (h.trans k)) (by simp) (by simp) (by simp) _).symm

/-- Realize an arrow between the restricted objects in the two chart trivializations. -/
def encode (q : W ⟶ T) (x : W ⟶ dom T L.p) (y : W ⟶ dom T N.p)
    (hx : x ≫ L.pr = q) (hy : y ≫ N.pr = q)
    (a : (res F q).obj X ⟶ (res F q).obj Y) : W.left ⟶ D.R :=
  (M.code (x ≫ L.pt) (y ≫ N.pt)
    ((L.atLift q x hx).hom ≫ a ≫ (N.atLift q y hy).inv)).val

theorem encode_inj (q : W ⟶ T) (x : W ⟶ dom T L.p) (y : W ⟶ dom T N.p)
    (hx : x ≫ L.pr = q) (hy : y ≫ N.pr = q) : Function.Injective (L.encode N q x y hx hy) := by
  intro a b h
  have he := (M.code (x ≫ L.pt) (y ≫ N.pt)).injective (show M.code _ _
    ((L.atLift q x hx).hom ≫ a ≫ (N.atLift q y hy).inv) = M.code _ _
    ((L.atLift q x hx).hom ≫ b ≫ (N.atLift q y hy).inv) from Subtype.ext h)
  exact (cancel_mono _).mp ((cancel_epi _).mp he)

theorem pre_encode (q : W ⟶ T) (x : W ⟶ dom T L.p) (y : W ⟶ dom T N.p)
    (hx : x ≫ L.pr = q) (hy : y ≫ N.pr = q)
    (a : (res F q).obj X ⟶ (res F q).obj Y) (j : Z ⟶ W) (q' : Z ⟶ T) (hq : j ≫ q = q') :
    j.left ≫ L.encode N q x y hx hy a = L.encode N q' (j ≫ x) (j ≫ y)
      (by rw [Category.assoc, hx, hq]) (by rw [Category.assoc, hy, hq])
      (pullHom a j q' q' hq hq) := by
  unfold encode
  rw [← M.pre _ _ _ j ((j ≫ x) ≫ L.pt) ((j ≫ y) ≫ N.pt)
      (Category.assoc ..).symm (Category.assoc ..).symm,
    pull_comp _ _ _ _ q' _ _ hq _, pull_comp _ _ _ _ q' _ _ hq _]
  simp only [atLift, pullIso, pullHom_pullHom]

/-- Decode an arbitrary cross arrow on the common cover. -/
theorem decode (a : CrossIso L.datum N.datum) :
    ∃ f : (res F (leg T (L.ov N))).obj X ⟶ (res F (leg T (L.ov N))).obj Y,
      L.encode N _ _ _ (L.first_pr N) (L.second_pr N) f = a.arrow ≫ π.r := by
  let c := M.code (L.first N ≫ L.pt) (L.second N ≫ N.pt)
  have hs : (a.arrow ≫ π.r) ≫ D.s = (L.first N ≫ L.pt).left := by
    rw [Category.assoc, ← π.src, ← Category.assoc, a.source]
    exact Category.assoc _ _ _
  have ht : (a.arrow ≫ π.r) ≫ D.t = (L.second N ≫ N.pt).left := by
    rw [Category.assoc, ← π.tgt, ← Category.assoc, a.target]
    exact Category.assoc _ _ _
  let r : {r : (dom T (L.ov N)).left ⟶ D.R // r ≫ D.s = (L.first N ≫ L.pt).left ∧
      r ≫ D.t = (L.second N ≫ N.pt).left} := ⟨a.arrow ≫ π.r, hs, ht⟩
  refine ⟨(L.atLift _ _ (L.first_pr N)).inv ≫ c.symm r ≫ (N.atLift _ _ (L.second_pr N)).hom, ?_⟩
  unfold encode
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  exact congrArg Subtype.val (c.apply_symm_apply r)

/-- The equivariance square becomes an equality of ordinary stack morphisms once
both transition arrows are replaced by the changes of trivialization. -/
theorem square_inj (q : W ⟶ T) (x x' : W ⟶ dom T L.p) (y y' : W ⟶ dom T N.p)
    (hx : x ≫ L.pr = q) (hx' : x' ≫ L.pr = q) (hy : y ≫ N.pr = q) (hy' : y' ≫ N.pr = q)
    (a b : (res F q).obj X ⟶ (res F q).obj Y)
    (ux : x.left ≫ L.p = x'.left ≫ L.p) (uy : y.left ≫ N.p = y'.left ≫ N.p)
    (h : (L.datum.transport x.left x'.left ux ≫ π.r) ≫ D.t =
      L.encode N q x' y' hx' hy' b ≫ D.s)
    (k : L.encode N q x y hx hy a ≫ D.t = (N.datum.transport y.left y'.left uy ≫ π.r) ≫ D.s)
    (e : D.join (L.datum.transport x.left x'.left ux ≫ π.r) (L.encode N q x' y' hx' hy' b) h =
      D.join (L.encode N q x y hx hy a) (N.datum.transport y.left y'.left uy ≫ π.r) k) :
    a = b := by
  simp only [L.transport_value q x x' hx hx', N.transport_value q y y' hy hy', encode] at e
  rw [← M.comp, ← M.comp] at e
  apply L.encode_inj N q x y' hx hy'
  simpa only [encode, Category.assoc, Iso.inv_hom_id_assoc] using e.symm

theorem overlap_match (a : CrossIso L.datum N.datum)
    (f : (res F (leg T (L.ov N))).obj X ⟶ (res F (leg T (L.ov N))).obj Y)
    (hf : L.encode N _ _ _ (L.first_pr N) (L.second_pr N) f = a.arrow ≫ π.r)
    (q : W ⟶ T) (i j : W ⟶ dom T (L.ov N))
    (hi : i ≫ leg T (L.ov N) = q) (hj : j ≫ leg T (L.ov N) = q) :
    pullHom f i q q hi hi = pullHom f j q q hj hj := by
  have hij : i.left ≫ L.ov N = j.left ≫ L.ov N := congrArg Over.Hom.left (hi.trans hj.symm)
  have he := congrArg (· ≫ π.r) (a.natural i.left j.left hij)
  dsimp only [CrossLeft, CrossRight] at he
  have ei := L.pre_encode N _ _ _ (L.first_pr N) (L.second_pr N) f i q hi
  have ej := L.pre_encode N _ _ _ (L.first_pr N) (L.second_pr N) f j q hj
  rw [hf, ← Category.assoc] at ei ej
  simp only [π.join, ei, ej] at he
  exact L.square_inj N q (i ≫ L.first N) (j ≫ L.first N) (i ≫ L.second N) (j ≫ L.second N)
    (by rw [Category.assoc, first_pr, hi]) (by rw [Category.assoc, first_pr, hj])
    (by rw [Category.assoc, second_pr, hi]) (by rw [Category.assoc, second_pr, hj])
    _ _ _ _ _ _ he

instance ov_etale : Etale (leg T (L.ov N)).left := by
  change Etale (pullback.fst L.p N.p ≫ L.p)
  infer_instance
instance ov_surj : Surjective (leg T (L.ov N)).left := by
  change Surjective (pullback.fst L.p N.p ≫ L.p)
  infer_instance

/-- Every compatible arrow on the common cover comes from exactly one stack morphism. -/
theorem bijective_cross [F.IsStack (Scheme.etaleTopology.over S)] :
    Function.Bijective (L.cross N) := by
  constructor
  · intro f g h
    apply res_injective (leg T (L.ov N))
    apply L.encode_inj N _ _ _ (L.first_pr N) (L.second_pr N)
    exact (L.exists_arrow N f).choose_spec.2.2.symm.trans
      ((congrArg (fun a : CrossIso L.datum N.datum ↦ a.arrow ≫ π.r) h).trans
        (L.exists_arrow N g).choose_spec.2.2)
  · intro a
    obtain ⟨f, hf⟩ := L.decode N a
    obtain ⟨g, hg, _⟩ := descendHom f (L.overlap_match N a f hf)
    refine ⟨g, CrossIso.eq_of_arrow_eq (π.ext ((L.arrow_s N g).trans a.source.symm) ?_)⟩
    rw [← hg] at hf
    exact (L.exists_arrow N g).choose_spec.2.2.trans hf

end Local

section Realize
variable (P : Descent H)

abbrev anchor := point π P.datum.obj P.datum.over

theorem eq_base (q : W ⟶ T) (x y : W ⟶ dom T P.p)
    (hx : x ≫ leg T P.p = q) (hy : y ≫ leg T P.p = q) :
    x.left ≫ P.p = y.left ≫ P.p := congrArg Over.Hom.left (hx.trans hy.symm)

/-- Read the transition arrow in the given target, using local full faithfulness. -/
def readArrow (q : W ⟶ T) (x y : W ⟶ dom T P.p)
    (hx : x ≫ leg T P.p = q) (hy : y ≫ leg T P.p = q) :
    (res F (x ≫ anchor π P)).obj M.A ⟶ (res F (y ≫ anchor π P)).obj M.A :=
  (M.code _ _).symm ⟨P.datum.transport x.left y.left (eq_base P q x y hx hy) ≫ π.r,
    by rw [Category.assoc, ← π.src, ← Category.assoc, Datum.transport_s, Category.assoc]; rfl,
    by rw [Category.assoc, ← π.tgt, ← Category.assoc, Datum.transport_t, Category.assoc]; rfl⟩

theorem readArrow_code (q : W ⟶ T) (x y : W ⟶ dom T P.p)
    (hx : x ≫ leg T P.p = q) (hy : y ≫ leg T P.p = q) :
    (M.code _ _ (readArrow M π P q x y hx hy)).val =
      P.datum.transport x.left y.left (eq_base P q x y hx hy) ≫ π.r := by
  unfold readArrow
  rw [Equiv.apply_symm_apply]

/-- Transport the Čech datum to a cocycle in the target stack. -/
def transition : Transition M.A (leg T P.p) (anchor π P) where
  hom := readArrow M π P
  pre j q q' hq x y hx hy := by
    apply (M.code _ _).injective
    apply Subtype.ext
    rw [M.pre, readArrow_code, readArrow_code, ← Category.assoc, Datum.pre_transport]
    rfl
  self q x hx := by
    apply (M.code _ _).injective
    apply Subtype.ext
    rw [readArrow_code, Datum.transport_refl, M.unit]
    change (x.left ≫ P.datum.obj ≫ H.unit) ≫ π.r = (x.left ≫ P.datum.obj ≫ π.u) ≫ D.unit
    simp only [Category.assoc, π.unit]
  comp q x y z hx hy hz := by
    apply (M.code _ _).injective
    apply Subtype.ext
    simp only [M.comp, readArrow_code]
    rw [← π.join _ _ (by simp), Datum.transport_comp]

/-- Effective descent restores the given chart and its actual specified arrow. -/
theorem realize [F.IsStack (Scheme.etaleTopology.over S)] :
    ∃ (X : Value F T) (L : Local M π X), L.obj = P := by
  let : Etale (leg T P.p).left := P.et
  let : Surjective (leg T P.p).left := P.surj
  obtain ⟨X, e, he⟩ := (transition M π P).effective
  let L : Local M π X := ⟨P.V, P.p, P.datum.obj, P.datum.over, e⟩
  have ha : L.arrow L (𝟙 X) = P.datum.arrow := by
    apply π.ext ((L.arrow_s L _).trans P.datum.source.symm)
    let q := leg T (L.ov L)
    have ht := he q (L.first L) (L.second L) (L.first_pr L) (L.second_pr L)
    have hc := readArrow_code M π P q (L.first L) (L.second L) (L.first_pr L) (L.second_pr L)
    change _ = readArrow M π P q (L.first L) (L.second L) (L.first_pr L) (L.second_pr L) at ht
    rw [← ht] at hc
    have ee : pullback.lift (pullback.fst P.p P.p) (pullback.snd P.p P.p)
        pullback.condition = 𝟙 _ := by apply pullback.hom_ext <;> simp
    refine (L.exists_arrow L (𝟙 X)).choose_spec.2.2.trans ?_
    unfold Local.value
    rw [(res F (leg T (L.ov L))).map_id, Category.id_comp]
    refine hc.trans ?_
    change (pullback.lift (pullback.fst P.p P.p) (pullback.snd P.p P.p)
      pullback.condition ≫ P.datum.arrow) ≫ π.r = _
    rw [ee, Category.id_comp]
  refine ⟨X, L, ?_⟩
  have hd : L.datum = P.datum := by
    unfold Local.datum
    congr 1
  exact congrArg (fun d : Datum H P.p ↦ (⟨P.V, P.p, d⟩ : Descent H)) hd

end Realize

/-- Use any one local lift per object. -/
def liftOf (X : Value F T) : Local M π X := (hasLocal M π X).some

section Comparison
variable [GroupoidLaws H]

def compare : Value F T ⥤ Descent H where
  obj X := (liftOf M π X).obj
  map {X Y} f := (liftOf M π X).cross (liftOf M π Y) f
  map_id _ := CrossIso.eq_of_arrow_eq rfl
  map_comp {_ Y _} f g := Local.cross_comp _ (liftOf M π Y) _ f g

def compareIso {X : Value F T} (L : Local M π X) : (compare M π).obj X ≅ L.obj :=
  asIso (show (compare M π).obj X ⟶ L.obj from (liftOf M π X).cross L (𝟙 _))

variable [F.IsStack (Scheme.etaleTopology.over S)]

instance compare_full : (compare M π).Full where
  map_surjective {X Y} := ((liftOf M π X).bijective_cross (liftOf M π Y)).surjective

instance compare_faithful : (compare M π).Faithful where
  map_injective {X Y} := ((liftOf M π X).bijective_cross (liftOf M π Y)).injective

instance compare_essSurj : (compare M π).EssSurj where
  mem_essImage P := by
    obtain ⟨X, L, rfl⟩ := realize M π P
    exact ⟨X, ⟨compareIso M π L⟩⟩

instance compare_isEquivalence : (compare M π).IsEquivalence where

/-- The value category of the given stack is equivalent to the groupoid of presentations. -/
def valueEquivalence : Value F T ≌ Descent H := (compare M π).asEquivalence

end Comparison

/-! ## Compatibility with geometric restriction -/

/-- The compositor of the given pseudofunctor, evaluated at an object. -/
def iter (b : U ⟶ T) (p : V ⟶ U) (X : Value F T) :
    (res F (p ≫ b)).obj X ≅ (res F p).obj ((res F b).obj X) :=
  (Cat.Hom.toNatIso (F.mapComp' b.op.toLoc p.op.toLoc (p ≫ b).op.toLoc rfl)).app X

theorem pull_iter (b : U ⟶ T) (p : V ⟶ U) (X : Value F T)
    (i : W ⟶ V) (q : W ⟶ U) (hi : i ≫ p = q) :
    pullHom (iter b p X).hom i (q ≫ b) q (by rw [← Category.assoc, hi]) hi =
      (iter b q X).hom := by
  subst q
  dsimp [pullHom, iter]
  rw [F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc _ _ _ _ _ _ _ rfl (by aesop)]
  simp

theorem iter_natural (b : U ⟶ T) (p : V ⟶ U) {X Y : Value F T} (f : X ⟶ Y) :
    (iter b p X).hom ≫ (res F p).map ((res F b).map f) ≫ (iter b p Y).inv =
      (res F (p ≫ b)).map f :=
  F.mapComp'_naturality_2 b.op.toLoc p.op.toLoc (p ≫ b).op.toLoc rfl f

abbrev root (S : Scheme.{0}) := Over.mk (𝟙 S)
variable {B : Scheme.{0}} (b : B ⟶ S)

abbrev baseMap : Over.mk b ⟶ root S := Over.homMk b (Category.comp_id _)

/-- Restriction in the stack, independently of any choice of atlas. -/
abbrev restrictStack (F : Target S) (b : B ⟶ S) := res F (baseMap b)

namespace Local
variable {M} {X Y : Value F (root S)} (L : Local M (Projection.original D) X)
  (N : Local M (Projection.original D) Y)

abbrev coverMap : dom (Over.mk b) (pullback.fst b L.p) ⟶ dom (root S) L.p :=
  Over.homMk (pullback.snd b L.p) (by
    change pullback.snd b L.p ≫ L.p ≫ 𝟙 S = pullback.fst b L.p ≫ b
    exact (congrArg (pullback.snd b L.p ≫ ·) (Category.comp_id L.p)).trans pullback.condition.symm)

abbrev newPoint := point (Projection.fibre D b) (L.datum.baseChange b).obj
  (L.datum.baseChange b).over

theorem cover_pt : L.coverMap b ≫ L.pt = L.newPoint b := by
  apply Over.OverMorphism.ext
  change pullback.snd b L.p ≫ L.u ≫ 𝟙 _ = (L.datum.baseChange b).obj ≫ BaseChange.uMap b D
  rw [Category.comp_id, Datum.baseChange_obj_map]
  rfl

theorem cover_pr : L.coverMap b ≫ L.pr = leg (Over.mk b) (pullback.fst b L.p) ≫ baseMap b :=
  Over.OverMorphism.ext pullback.condition.symm

/-- Pull a chosen lift to the fibre using the actual pullback cover. -/
def fibre : Local M (Projection.fibre D b) ((restrictStack F b).obj X) where
  V := pullback b L.p
  p := pullback.fst b L.p
  u := (L.datum.baseChange b).obj
  h := (L.datum.baseChange b).over
  e := pullIso L.e (L.coverMap b) _ _ (L.cover_pt b) (L.cover_pr b) ≪≫
    iter (baseMap b) (leg (Over.mk b) (pullback.fst b L.p)) X

theorem fibre_atLift (q : W ⟶ Over.mk b) (x : W ⟶ dom (Over.mk b) (pullback.fst b L.p))
    (hx : x ≫ (L.fibre b).pr = q) :
    (L.fibre b).atLift q x hx =
      pullIso L.e (x ≫ L.coverMap b) (x ≫ L.newPoint b) (q ≫ baseMap b)
        (by rw [Category.assoc, L.cover_pt])
        (by rw [Category.assoc, L.cover_pr, ← Category.assoc]; exact congrArg (· ≫ baseMap b) hx)
      ≪≫ iter (baseMap b) q X := by
  apply Iso.ext
  dsimp only [atLift, fibre, pullIso, Iso.trans_hom]
  rw [pull_comp _ _ _ _ (q ≫ baseMap b) _ _ (by rw [← Category.assoc]; exact congrArg (· ≫ baseMap b) hx) _,
    pull_iter, pullHom_pullHom]

set_option maxHeartbeats 500000

theorem value_with_points (f : X ⟶ Y) (q : W ⟶ root S)
    (x : W ⟶ dom (root S) L.p) (y : W ⟶ dom (root S) N.p)
    (hx : x ≫ L.pr = q) (hy : y ≫ N.pr = q)
    (a c : W ⟶ Over.mk D.p) (ha : x ≫ L.pt = a) (hc : y ≫ N.pt = c) :
    (M.code a c ((pullIso L.e x a q ha hx).hom ≫ (res F q).map f ≫
      (pullIso N.e y c q hc hy).inv)).val = L.value N f q x y hx hy := by
  subst a c
  rfl

theorem fibre_pr (q : W ⟶ Over.mk b) (x : W ⟶ dom (Over.mk b) (pullback.fst b L.p))
    (hx : x ≫ (L.fibre b).pr = q) : (x ≫ L.coverMap b) ≫ L.pr = q ≫ baseMap b := by
  rw [Category.assoc, L.cover_pr, ← Category.assoc]
  exact congrArg (· ≫ baseMap b) hx

theorem fibre_value (f : X ⟶ Y) (q : W ⟶ Over.mk b)
    (x : W ⟶ dom (Over.mk b) (pullback.fst b L.p))
    (y : W ⟶ dom (Over.mk b) (pullback.fst b N.p))
    (hx : x ≫ (L.fibre b).pr = q) (hy : y ≫ (N.fibre b).pr = q) :
    (L.fibre b).value (N.fibre b) ((restrictStack F b).map f) q x y hx hy =
      L.value N f (q ≫ baseMap b) (x ≫ L.coverMap b) (y ≫ N.coverMap b)
        (L.fibre_pr b q x hx) (N.fibre_pr b q y hy) := by
  rw [← L.value_with_points N f _ _ _ (L.fibre_pr b q x hx) (N.fibre_pr b q y hy)
    (x ≫ L.newPoint b) (y ≫ N.newPoint b) (by rw [Category.assoc, L.cover_pt])
      (by rw [Category.assoc, N.cover_pt])]
  unfold value
  rw [fibre_atLift, fibre_atLift]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, restrictStack,
    reassoc_of% iter_natural (baseMap b) q f]
  rfl

/-- Compatibility on the common refinement, for all morphisms of stack objects. -/
theorem fibre_arrow (f : X ⟶ Y) :
    (L.fibre b).arrow (N.fibre b) ((restrictStack F b).map f) ≫ BaseChange.rMap b D =
      BaseChange.forget b L.p N.p ≫ L.arrow N f := by
  let A := L.fibre b
  let C := N.fibre b
  let q := leg (Over.mk b) (A.ov C)
  refine (A.exists_arrow C ((restrictStack F b).map f)).choose_spec.2.2.trans ?_
  rw [L.fibre_value b N f q (A.first C) (A.second C) (A.first_pr C) (A.second_pr C)]
  have h := L.arrow_value N f (q ≫ baseMap b) (A.first C ≫ L.coverMap b)
    (A.second C ≫ N.coverMap b) (L.fibre_pr b q _ (A.first_pr C))
    (N.fibre_pr b q _ (A.second_pr C)) (BaseChange.forget b L.p N.p)
    (BaseChange.forget_fst ..) (BaseChange.forget_snd ..)
  change _ ≫ L.arrow N f ≫ 𝟙 _ = _ at h
  rw [Category.comp_id] at h
  exact h.symm

theorem fibre_cross_arrow (f : X ⟶ Y) :
    ((L.fibre b).cross (N.fibre b) ((restrictStack F b).map f)).arrow =
      ((L.cross N f).baseChange b).arrow := by
  apply (Projection.fibre D b).ext
  · rw [CrossIso.source, CrossIso.source]; rfl
  · exact (L.fibre_arrow b N f).trans ((L.cross N f).baseChange_arrow b).symm

theorem fibre_datum : (L.fibre b).datum = L.datum.baseChange b := by
  have h := L.fibre_cross_arrow b L (𝟙 X)
  rw [(restrictStack F b).map_id, show L.cross L (𝟙 X) = CrossIso.refl L.datum from
    CrossIso.eq_of_arrow_eq rfl, CrossIso.baseChange_refl] at h
  have ha : (L.fibre b).datum.arrow = (L.datum.baseChange b).arrow := h
  suffices ∀ {p : (pullback b L.p) ⟶ B} (d e : Datum (D.baseChange b) p),
      d.obj = e.obj → d.arrow = e.arrow → d = e from this _ _ rfl ha
  intro p d e hobj harr
  cases d; cases e; congr 1

theorem fibre_obj : (L.fibre b).obj = L.obj.pull b :=
  congrArg (fun d : Datum (D.baseChange b) (pullback.fst b L.p) ↦
    (⟨pullback b L.p, pullback.fst b L.p, d⟩ : Descent (D.baseChange b))) (L.fibre_datum b)

end Local

section Naturality

/-- Change of lift intertwines maps in the comparison functor. -/
theorem compareIso_square [GroupoidLaws H] {X Y : Value F T}
    (L : Local M π X) (N : Local M π Y) (f : X ⟶ Y) :
    (compare M π).map f ≫ (compareIso M π N).hom =
      (compareIso M π L).hom ≫ (show L.obj ⟶ N.obj from L.cross N f) := by
  change ((liftOf M π X).cross (liftOf M π Y) f).comp ((liftOf M π Y).cross N (𝟙 Y)) =
    ((liftOf M π X).cross L (𝟙 X)).comp (L.cross N f)
  rw [← Local.cross_comp, ← Local.cross_comp, Category.comp_id, Category.id_comp]

private abbrev onCover {A : Scheme.{0}} {p : A ⟶ S} [Etale p] [Surjective p]
    (d : Datum D p) : Descent D := ⟨A, p, d⟩

private theorem cast_cross [GroupoidLaws D] {A C : Scheme.{0}} {p : A ⟶ S} {r : C ⟶ S}
    [Etale p] [Surjective p] [Etale r] [Surjective r] {d d' : Datum D p} {e e' : Datum D r}
    (hd : d = d') (he : e = e') (f : CrossIso d e) (g : CrossIso d' e') (h : f.arrow = g.arrow) :
    (show onCover d ⟶ onCover e from f) ≫ eqToHom (congrArg onCover he) =
      eqToHom (congrArg onCover hd) ≫ (show onCover d' ⟶ onCover e' from g) := by
  subst d' e'
  have := CrossIso.eq_of_arrow_eq h
  subst g
  simp

variable [GroupoidLaws D]

theorem Local.fibre_square {X Y : Value F (root S)} (L : Local M (Projection.original D) X)
    (N : Local M (Projection.original D) Y) (f : X ⟶ Y) :
    (show (L.fibre b).obj ⟶ (N.fibre b).obj from
      (L.fibre b).cross (N.fibre b) ((restrictStack F b).map f)) ≫ eqToHom (N.fibre_obj b) =
    eqToHom (L.fibre_obj b) ≫ (restrictionFunctor (D := D) b).map
      (show L.obj ⟶ N.obj from L.cross N f) :=
  cast_cross (L.fibre_datum b) (N.fibre_datum b) _ _ (L.fibre_cross_arrow b N f)

/-- Comparison commutes with restriction, naturally in the stack object. The
square uses the original atlas on `S` and its actual pullback on `B`. -/
def restrictionIso : restrictStack F b ⋙ compare M (Projection.fibre D b) ≅
    compare M (Projection.original D) ⋙ restrictionFunctor b :=
  NatIso.ofComponents (fun X ↦
    let L := liftOf M (Projection.original D) X
    compareIso M (Projection.fibre D b) (L.fibre b) ≪≫ eqToIso (L.fibre_obj b)) (by
      intro X Y f
      let L := liftOf M (Projection.original D) X
      let N := liftOf M (Projection.original D) Y
      dsimp only [Functor.comp_map, Iso.trans_hom, eqToIso.hom]
      rw [← Category.assoc, compareIso_square M (Projection.fibre D b) (L.fibre b) (N.fibre b),
        Category.assoc, Local.fibre_square M b L N f, Category.assoc]
      rfl)

end Naturality

/-! ## The essential image in the given stack -/

variable [GroupoidLaws D] [F.IsStack (Scheme.etaleTopology.over S)]

/-- The comparison functor for the original value category. -/
abbrev overBase := compare M (Projection.original D)

/-- The comparison functor for the fibre atlas on `B` over `S`. -/
abbrev overFibre := compare M (Projection.fibre D b)

/-- The eligibility condition in the given stack is exactly the condition tested
by the Čech groupoid. No normality or generic-point condition is needed here. -/
theorem essImage_iff (Y : Value F (Over.mk b)) :
    (restrictStack F b).essImage Y ↔
      (restrictionFunctor (D := D) b).essImage ((overFibre M b).obj Y) := by
  constructor
  · rintro ⟨X, ⟨i⟩⟩
    exact ⟨(overBase M).obj X, ⟨((restrictionIso M b).app X).symm ≪≫
      (overFibre M b).mapIso i⟩⟩
  · rintro ⟨P, ⟨i⟩⟩
    let X := (overBase M).objPreimage P
    exact ⟨X, ⟨(overFibre M b).preimageIso ((restrictionIso M b).app X ≪≫
      (restrictionFunctor (D := D) b).mapIso ((overBase M).objObjPreimageIso P) ≪≫ i)⟩⟩

theorem eligible_iff (Y : Value F (Over.mk b)) :
    ((overFibre M b).obj Y).cls ∈ Descent.eligible D b ↔ (restrictStack F b).essImage Y :=
  (Descent.eligible_iff_essImage b _).trans (essImage_iff M b Y).symm

/-- The comparison lifted to the full subcategories of eligible objects. -/
def imageFunctor : (restrictStack F b).EssImageSubcategory ⥤
    (restrictionFunctor (D := D) b).EssImageSubcategory :=
  (restrictionFunctor (D := D) b).essImage.lift
    ((restrictStack F b).essImage.ι ⋙ overFibre M b) (fun Y ↦ (essImage_iff M b Y.obj).mp Y.property)

instance imageFunctor_full : (imageFunctor M b).Full := by
  unfold imageFunctor
  infer_instance

instance imageFunctor_faithful : (imageFunctor M b).Faithful := by
  unfold imageFunctor
  infer_instance

instance imageFunctor_essSurj : (imageFunctor M b).EssSurj where
  mem_essImage P := by
    let Y := (overFibre M b).objPreimage P.obj
    let i : (overFibre M b).obj Y ≅ P.obj := (overFibre M b).objObjPreimageIso P.obj
    have h : (restrictStack F b).essImage Y := (essImage_iff M b Y).mpr
      (Functor.essImage.ofIso i.symm P.property)
    exact ⟨⟨Y, h⟩, ⟨(restrictionFunctor (D := D) b).essImage.isoMk i⟩⟩

instance imageFunctor_isEquivalence : (imageFunctor M b).IsEquivalence where

/-- In particular the comparison retains all morphisms of eligible objects. -/
def imageEquivalence : (restrictStack F b).EssImageSubcategory ≌
    (restrictionFunctor (D := D) b).EssImageSubcategory := (imageFunctor M b).asEquivalence

/-- Comparison on isomorphism classes of eligible objects. -/
def imageClasses : Skeleton (restrictStack F b).EssImageSubcategory ≃
    Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory :=
  Equiv.ofBijective (imageFunctor M b).mapSkeleton.obj
    ⟨(imageFunctor M b).mapSkeleton_injective, (imageFunctor M b).mapSkeleton_surjective⟩

/-- Comparison on integral isomorphism classes. -/
def baseClasses : Skeleton (Value F (root S)) ≃ Skeleton (Descent D) :=
  Equiv.ofBijective (overBase M).mapSkeleton.obj
    ⟨(overBase M).mapSkeleton_injective, (overBase M).mapSkeleton_surjective⟩

include M in
theorem card_image : Nat.card (Skeleton (restrictStack F b).EssImageSubcategory) =
    Nat.card (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) :=
  Nat.card_congr (imageClasses M b)

end Main

section Generic
variable {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {V : (Spec (CommRingCat.of R)).Opens} {D : Atlas V.toScheme} [GroupoidLaws D]
  {F : Target V.toScheme} [F.IsStack (Scheme.etaleTopology.over V.toScheme)]
  (M : Presentation F D) (η : Spec (CommRingCat.of K) ⟶ V.toScheme)
  (h : η ≫ V.ι = Spec.map (CommRingCat.ofHom (algebraMap R K)))

/-- Over an open in a normal affine domain, the stack's own restriction to
its fraction field is fully faithful. -/
def genericFullyFaithful : (restrictStack F η).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := overFibre M η)
    (((Functor.FullyFaithful.ofFullyFaithful (overBase M)).comp
      (genericRestrictionFullyFaithful (D := D) η h)).ofIso (restrictionIso M η).symm)

/-- The integral value category is equivalent to the eligible generic objects
inside the given stack, by its actual restriction functor. -/
def genericImageEquivalence : Value F (root V.toScheme) ≌
    (restrictStack F η).EssImageSubcategory := by
  let ff := genericFullyFaithful M η h
  letI := ff.full
  letI := ff.faithful
  exact (restrictStack F η).toEssImage.asEquivalence

end Generic

section Rows
open NumberField ZeroJoin OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
  Q478.External
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {F : Target (placeOpen K s).toScheme} [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)]
  (M₀ : Presentation F D) {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {m : ℕ} {L : Fin m → Batch D}

/-- Applying a certified enumeration to a generic stack object recognizes
exactly the essential image, independent of its chosen presentation. -/
theorem occurs_iff_unique (h : CategoricalRows b L) (Y : Value F (Over.mk b)) :
    (restrictStack F b).essImage Y ↔ ∃! r : Row L, Occurs b L ((overFibre M₀ b).obj Y) r :=
  (essImage_iff M₀ b Y).trans (h.1 _)

/-- The output rows distinguish stack objects up to actual isomorphism. -/
theorem same_row_iff (h : CategoricalRows b L) {Y Z : Value F (Over.mk b)} {r t : Row L}
    (hy : Occurs b L ((overFibre M₀ b).obj Y) r) (hz : Occurs b L ((overFibre M₀ b).obj Z) t) :
    r = t ↔ Nonempty (Y ≅ Z) := by
  rw [← h.2.2.1 _ _ _ _ hy hz]
  exact ⟨Nonempty.map (overFibre M₀ b).preimageIso, Nonempty.map (overFibre M₀ b).mapIso⟩

/-- The row labelling of the essential image, with its incidence law on stack objects. -/
theorem row_bijection (h : CategoricalRows b L) :
    ∃ e : Skeleton (restrictStack F b).EssImageSubcategory ≃ Row L,
      ∀ Y r, e (toSkeleton Y) = r ↔ Occurs b L ((overFibre M₀ b).obj Y.obj) r := by
  obtain ⟨e, he⟩ := h.2.2.2.2
  refine ⟨(imageClasses M₀ b).trans e, ?_⟩
  intro Y r
  change e ((imageFunctor M₀ b).mapSkeleton.obj (toSkeleton Y)) = r ↔ _
  rw [Functor.mapSkeleton_obj_toSkeleton, he]
  rfl

include M₀ in
/-- Both counts refer to isomorphism classes. -/
theorem row_counts (h : CategoricalRows b L) :
    Finite (Skeleton (Value F (root (placeOpen K s).toScheme))) ∧
    Finite (Skeleton (restrictStack F b).EssImageSubcategory) ∧
    Nat.card (Skeleton (Value F (root (placeOpen K s).toScheme))) = ∑ i, (L i).t ∧
    Nat.card (Skeleton (restrictStack F b).EssImageSubcategory) = ∑ i, (L i).t := by
  obtain ⟨hi, hg, ci, cg⟩ := h.counts
  exact ⟨Finite.of_equiv _ (baseClasses M₀).symm, Finite.of_equiv _ (imageClasses M₀ b).symm,
    (Nat.card_congr (baseClasses M₀)).trans ci, (card_image M₀ b).trans cg⟩

end Rows

#print axioms Local.bijective_cross
#print axioms realize
#print axioms valueEquivalence
#print axioms restrictionIso
#print axioms essImage_iff
#print axioms imageEquivalence
#print axioms card_image
#print axioms genericFullyFaithful
#print axioms genericImageEquivalence
#print axioms occurs_iff_unique
#print axioms same_row_iff
#print axioms row_bijection
#print axioms row_counts

end
end Positive.Output.AtlasComparison
