import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.EqToHom
import Q478.FormsEnumeration
import Q478.Forms

/-!
# Split equivariant torsors for the groupoid of atlas points (Theorem 3.2)

Take `C` to be the groupoid of points and arrows over a splitting field, with the
Galois group acting by functors. A right torsor has fibres over the source points.
A frame at `x` identifies these fibres with the arrows into `x`. The identification
need not be equivariant. Its defect is exactly an `ArrowCocycle`.

This is the groupoid-of-points part of descent. Identifying these torsors with objects
of a stack over the ground field requires geometric descent separately.
-/

open CategoryTheory

namespace Q478.Forms.TwistClasses

noncomputable section

universe v u w

/-- A strict left action. Functor composition in Lean is written in diagrammatic order. -/
structure StrictAction (Γ : Type w) [Group Γ] (C : Type u) [Groupoid.{v} C] where
  act : Γ → C ⥤ C
  one : act 1 = 𝟭 C
  mul : ∀ s t, act (s * t) = act t ⋙ act s

variable {Γ : Type w} [Group Γ] {C : Type u} [Groupoid.{v} C]
  (D : StrictAction Γ C) {x y z : C}

/-- The source comparison for a product of two group elements. -/
def StrictAction.cmp (s t : Γ) (x : C) :
    (D.act (s * t)).obj x ⟶ (D.act s).obj ((D.act t).obj x) :=
  (eqToHom (D.mul s t)).app x

theorem StrictAction.cmp_naturality (s t : Γ) (f : x ⟶ y) :
    (D.act (s * t)).map f ≫ D.cmp s t y = D.cmp s t x ≫ (D.act s).map ((D.act t).map f) :=
  (eqToHom (D.mul s t)).naturality f

/-- A nonempty, simply transitive right groupoid action with compatible Galois transport.
The condition `principal` expresses unique division by a point of any nonempty fibre. -/
structure Torsor where
  fiber : C → Type v
  inhabited : ∃ x, Nonempty (fiber x)
  pull : ∀ {x y : C}, (x ⟶ y) → fiber y → fiber x
  pull_id : ∀ {x} (p : fiber x), pull (𝟙 x) p = p
  pull_comp : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z) (p : fiber z),
    pull (f ≫ g) p = pull f (pull g p)
  principal : ∀ {x} (p : fiber x) (y : C), Function.Bijective (fun f : y ⟶ x ↦ pull f p)
  move : ∀ s : Γ, ∀ {x}, fiber x → fiber ((D.act s).obj x)
  move_pull : ∀ (s : Γ) {x y} (f : x ⟶ y) (p : fiber y),
    move s (pull f p) = pull ((D.act s).map f) (move s p)
  move_mul : ∀ (s t : Γ) {x} (p : fiber x),
    move (s * t) p = pull (D.cmp s t x) (move s (move t p))

variable {D}

namespace Torsor

/-- Isomorphisms respect both the groupoid action and the Galois transport. -/
structure Hom (P Q : Torsor D) where
  app : ∀ x, P.fiber x ≃ Q.fiber x
  natural : ∀ {x y} (f : x ⟶ y) (p : P.fiber y), app x (P.pull f p) = Q.pull f (app y p)
  equivariant : ∀ (s : Γ) {x} (p : P.fiber x),
    app _ (P.move s p) = Q.move s (app x p)

variable {P Q R : Torsor D}

@[ext] theorem Hom.ext {a b : Hom P Q} (h : ∀ x p, a.app x p = b.app x p) : a = b := by
  have he : a.app = b.app := funext fun x ↦ Equiv.ext (h x)
  cases a
  cases b
  congr

def Hom.refl (P : Torsor D) : Hom P P where
  app x := Equiv.refl (P.fiber x)
  natural _ _ := rfl
  equivariant _ {_} _ := rfl

def Hom.trans (a : Hom P Q) (b : Hom Q R) : Hom P R where
  app x := (a.app x).trans (b.app x)
  natural f p := by simp only [Equiv.trans_apply, a.natural, b.natural]
  equivariant s {_} p := by simp only [Equiv.trans_apply, a.equivariant, b.equivariant]

def Hom.symm (a : Hom P Q) : Hom Q P where
  app x := (a.app x).symm
  natural {x y} f p := by
    apply (a.app x).injective
    rw [Equiv.apply_symm_apply, a.natural, Equiv.apply_symm_apply]
  equivariant s {x} p := by
    apply (a.app ((D.act s).obj x)).injective
    rw [Equiv.apply_symm_apply, a.equivariant, Equiv.apply_symm_apply]

instance : Groupoid (Torsor D) where
  Hom := Hom
  id := Hom.refl
  comp := Hom.trans
  inv := Hom.symm
  id_comp _ := Hom.ext (fun _ _ ↦ rfl)
  comp_id _ := Hom.ext (fun _ _ ↦ rfl)
  assoc _ _ _ := Hom.ext (fun _ _ ↦ rfl)
  inv_comp a := Hom.ext (fun x p ↦ (a.app x).apply_symm_apply p)
  comp_inv a := Hom.ext (fun x p ↦ (a.app x).symm_apply_apply p)

/-- A frame gives coordinates on each fibre, including the empty ones. -/
def frame (P : Torsor D) (p : P.fiber x) (y : C) : (y ⟶ x) ≃ P.fiber y :=
  Equiv.ofBijective _ (P.principal p y)

@[simp] theorem frame_apply (p : P.fiber x) (f : y ⟶ x) : P.frame p y f = P.pull f p := rfl

/-- There is exactly one arrow carrying `p` to its Galois translate. -/
def arrow (P : Torsor D) (p : P.fiber x) (s : Γ) : (D.act s).obj x ⟶ x :=
  (P.frame p _).symm (P.move s p)

@[simp] theorem pull_arrow (P : Torsor D) (p : P.fiber x) (s : Γ) :
    P.pull (P.arrow p s) p = P.move s p :=
  (P.frame p _).apply_symm_apply _

theorem arrow_mul (P : Torsor D) (p : P.fiber x) (s t : Γ) :
    P.arrow p (s * t) = D.cmp s t x ≫ (D.act s).map (P.arrow p t) ≫ P.arrow p s := by
  apply (P.frame p _).injective
  simp only [frame_apply, P.pull_comp, P.pull_arrow, ← P.move_pull, P.move_mul]

/-- The square of descent arrows forced by an equivariant isomorphism, for arbitrary
frames and possibly different anchors. -/
theorem arrow_square (e : P.Hom Q) (p : P.fiber x) (q : Q.fiber y)
    (h : x ⟶ y) (he : Q.pull h q = e.app x p) (s : Γ) :
    P.arrow p s ≫ h = (D.act s).map h ≫ Q.arrow q s := by
  apply (Q.frame q _).injective
  simp only [frame_apply, Q.pull_comp, Q.pull_arrow, he, ← e.natural, P.pull_arrow,
    e.equivariant, ← Q.move_pull]

end Torsor

variable (D)

abbrev StrictAction.Arrow (x : C) (s : Γ) := (D.act s).obj x ⟶ x

/-- `aₛ ∘ s(aₜ)`, with the source identified by the functor action law. -/
def StrictAction.prodArrow (x : C) (s t : Γ) (a : D.Arrow x s) (b : D.Arrow x t) :
    D.Arrow x (s * t) :=
  D.cmp s t x ≫ (D.act s).map b ≫ a

abbrev Twist (x : C) :=
  { a : ∀ s, D.Arrow x s // ArrowCocycle (D.prodArrow x) a }

variable {D}

/-- Reading a cocycle from a frame uses only unique division in the torsor. -/
def Torsor.ofFrame (P : Torsor D) (p : P.fiber x) : Twist D x :=
  ⟨P.arrow p, P.arrow_mul p⟩

/-- The unit equation is forced by the multiplicative test, with no extra filter. -/
theorem twist_one (a : Twist D x) : a.val 1 = (eqToHom D.one).app x := by
  have product_at (s : Γ) (e : s = 1 * 1) :
      a.val s = (eqToHom ((congrArg D.act e).trans (D.mul 1 1))).app x ≫
        (D.act 1).map (a.val 1) ≫ a.val 1 := by
    subst s
    exact a.property 1 1
  have normalize (F : C ⥤ C) (h : F = 𝟭 C) (e : F = F ⋙ F) (f : F.obj x ⟶ x)
      (hf : f = (eqToHom e).app x ≫ F.map f ≫ f) : f = (eqToHom h).app x := by
    subst F
    change f = 𝟙 x ≫ f ≫ f at hf
    change f = 𝟙 x
    apply (cancel_mono f).mp
    exact ((Category.id_comp (f ≫ f)).symm.trans hf.symm).trans (Category.id_comp f).symm
  exact normalize _ D.one _ _ (product_at 1 (one_mul 1).symm)

theorem Torsor.move_one (P : Torsor D) (p : P.fiber x) :
    P.move 1 p = P.pull ((eqToHom D.one).app x) p := by
  rw [← twist_one (P.ofFrame p)]
  exact (P.pull_arrow p 1).symm

private theorem Torsor.sigma_pull (P : Torsor D) {A B : C ⥤ C} (e : A = B)
    (x : C) (p : P.fiber (B.obj x)) :
    (⟨A.obj x, P.pull ((eqToHom e).app x) p⟩ : Σ y, P.fiber y) = ⟨B.obj x, p⟩ := by
  subst B
  exact congrArg (Sigma.mk (A.obj x)) (P.pull_id p)

/-- On the total space the semilinear transport is an ordinary group action. -/
@[instance_reducible]
def Torsor.totalAction (P : Torsor D) : MulAction Γ (Σ y, P.fiber y) where
  smul s b := ⟨(D.act s).obj b.1, P.move s b.2⟩
  one_smul := by
    rintro ⟨x, p⟩
    change (⟨(D.act 1).obj x, P.move 1 p⟩ : Σ y, P.fiber y) = ⟨x, p⟩
    rw [P.move_one]
    exact P.sigma_pull D.one x p
  mul_smul := by
    rintro s t ⟨x, p⟩
    change (⟨(D.act (s * t)).obj x, P.move (s * t) p⟩ : Σ y, P.fiber y) =
      ⟨(D.act s).obj ((D.act t).obj x), P.move s (P.move t p)⟩
    rw [P.move_mul]
    exact P.sigma_pull (D.mul s t) x (P.move s (P.move t p))

/-- The twisted target fibre. Over `y` the points are arrows `y ⟶ x` and the
semilinear action on `f` is `aₛ ∘ s(f)` as in the proof of Theorem 3.2. -/
def model (a : Twist D x) : Torsor D where
  fiber y := y ⟶ x
  inhabited := ⟨x, ⟨𝟙 x⟩⟩
  pull f g := f ≫ g
  pull_id g := Category.id_comp g
  pull_comp f g h := Category.assoc f g h
  principal p y := ((asIso p).homToEquiv (Z := y)).bijective
  move s {_} f := (D.act s).map f ≫ a.val s
  move_pull s {_ _} f p := by rw [Functor.map_comp, Category.assoc]
  move_mul s t {_} f := by
    rw [a.property s t, StrictAction.prodArrow, ← Category.assoc, D.cmp_naturality,
      Functor.map_comp, Category.assoc, Category.assoc]

/-- Evaluation at a frame trivializes the torsor with the recovered twisted action. -/
def Torsor.frameIso (P : Torsor D) (p : P.fiber x) : (model (P.ofFrame p)).Hom P where
  app := P.frame p
  natural f g := P.pull_comp f g p
  equivariant s {y} f := by
    change y ⟶ x at f
    change P.pull ((D.act s).map f ≫ P.arrow p s) p = P.move s (P.pull f p)
    rw [P.pull_comp, P.pull_arrow, P.move_pull]

/-- A compatible arrow. Keeping both anchors variable also detects change of anchor. -/
def Intertwines (a : Twist D x) (b : Twist D y) (h : x ⟶ y) : Prop :=
  ∀ s, a.val s ≫ h = (D.act s).map h ≫ b.val s

def Gauge (a : Twist D x) (b : Twist D y) : Prop := ∃ h, Intertwines a b h

variable {a : Twist D x} {b : Twist D y}

/-- Postcomposition by a compatible arrow gives an isomorphism on all fibres. -/
def Intertwines.post {h : x ⟶ y} (hh : Intertwines a b h) : (model a).Hom (model b) where
  app _ := (asIso h).homToEquiv
  natural f g := Category.assoc f g h
  equivariant s {z} f := by
    change z ⟶ x at f
    change ((D.act s).map f ≫ a.val s) ≫ h = (D.act s).map (f ≫ h) ≫ b.val s
    rw [Category.assoc, hh s, Functor.map_comp, Category.assoc]

theorem model_apply (e : (model a).Hom (model b)) (f : z ⟶ x) :
    e.app z f = f ≫ (e.app x (𝟙 x) : x ⟶ y) := by
  have he : e.app z (f ≫ 𝟙 x) = f ≫ (e.app x (𝟙 x) : x ⟶ y) := e.natural f (𝟙 x)
  rwa [Category.comp_id] at he

/-- Full faithfulness on arrows, before taking any quotient. The inverse evaluates at `𝟙 x`. -/
def modelHomEquiv (a : Twist D x) (b : Twist D y) :
    {h : x ⟶ y // Intertwines a b h} ≃ (model a).Hom (model b) where
  toFun h := h.property.post
  invFun e := ⟨e.app x (𝟙 x), by
    intro s
    have he := e.equivariant s (𝟙 x)
    change e.app _ ((D.act s).map (𝟙 x) ≫ a.val s) =
      (D.act s).map (e.app x (𝟙 x) : x ⟶ y) ≫ b.val s at he
    have hi : (D.act s).map (𝟙 x) ≫ a.val s = a.val s := by
      rw [(D.act s).map_id, Category.id_comp]
    exact (model_apply e (a.val s)).symm.trans
      ((congrArg (e.app ((D.act s).obj x)) hi.symm).trans he)⟩
  left_inv h := Subtype.ext (Category.id_comp h.val)
  right_inv e := Torsor.Hom.ext fun _ f ↦ (model_apply e f).symm

theorem gauge_iff_iso (a : Twist D x) (b : Twist D y) :
    Gauge a b ↔ IsIsomorphic (model a) (model b) := by
  rw [Groupoid.isIsomorphic_iff_nonempty_hom]
  exact nonempty_subtype.symm.trans (modelHomEquiv a b).nonempty_congr

/-- The ambient quotient forgets the frame and even the choice of anchor. -/
abbrev Classes (D : StrictAction Γ C) := Quotient (isIsomorphicSetoid (Torsor D))

def isoClass (P : Torsor D) : Classes D := Quotient.mk _ P

def descend (a : Twist D x) : Classes D := isoClass (model a)

theorem descend_eq_iff (a : Twist D x) (b : Twist D y) :
    descend a = descend b ↔ Gauge a b :=
  Quotient.eq.trans (gauge_iff_iso a b).symm

@[simp] theorem descend_ofFrame (P : Torsor D) (p : P.fiber x) :
    descend (P.ofFrame p) = isoClass P :=
  Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨P.frameIso p⟩)

/-- Applies even when the chosen points of the two torsors lie over different anchors. -/
theorem ofFrame_gauge_iff {P Q : Torsor D} (p : P.fiber x) (q : Q.fiber y) :
    Gauge (P.ofFrame p) (Q.ofFrame q) ↔ IsIsomorphic P Q := by
  rw [← descend_eq_iff, descend_ofFrame, descend_ofFrame]
  exact Quotient.eq

theorem gauge_equivalence (D : StrictAction Γ C) (x : C) :
    Equivalence (Gauge (D := D) (x := x) (y := x)) := by
  refine ⟨fun a ↦ (descend_eq_iff a a).mp rfl, ?_, ?_⟩
  · intro a b h
    exact (descend_eq_iff b a).mp ((descend_eq_iff a b).mpr h).symm
  · intro a b c h k
    exact (descend_eq_iff a c).mp (((descend_eq_iff a b).mpr h).trans
      ((descend_eq_iff b c).mpr k))

def gaugeSetoid (D : StrictAction Γ C) (x : C) : Setoid (Twist D x) :=
  ⟨Gauge, gauge_equivalence D x⟩

/-- Splitting at `x` only asks for a point. No frame is specified on the class. -/
def SplitAt (x : C) : Classes D → Prop :=
  Quotient.lift (fun P : Torsor D ↦ Nonempty (P.fiber x)) (by
    intro P Q h
    obtain ⟨e⟩ := Groupoid.isIsomorphic_iff_nonempty_hom.mp h
    exact propext ((Torsor.Hom.app e x).nonempty_congr))

theorem splitAt_iff (x : C) (c : Classes D) :
    SplitAt x c ↔ ∃ a : Twist D x, descend a = c := by
  constructor
  · induction c using Quotient.inductionOn with
    | _ P =>
      rintro ⟨p⟩
      exact ⟨P.ofFrame p, descend_ofFrame P p⟩
  · rintro ⟨a, rfl⟩
    exact ⟨𝟙 x⟩

/-- Once a class splits at one anchor, its possible anchors are precisely the objects
in that component. Thus different geometric components cannot contribute the same class. -/
theorem splitAt_iff_arrow {c : Classes D} (hc : SplitAt x c) (y : C) :
    SplitAt y c ↔ Nonempty (y ⟶ x) := by
  obtain ⟨a, rfl⟩ := (splitAt_iff x c).mp hc
  exact Iff.rfl

/-- Gauge orbits classify all split torsors. In particular, no section of the frame
map and no classification or effectiveness assumption enters the statement. -/
def classEquiv (D : StrictAction Γ C) (x : C) :
    Quotient (gaugeSetoid D x) ≃ {c : Classes D // SplitAt x c} :=
  Equiv.ofBijective
    (Quotient.lift (fun a : Twist D x ↦
      (⟨descend a, (splitAt_iff x _).mpr ⟨a, rfl⟩⟩ : {c : Classes D // SplitAt x c}))
      (fun a b h ↦ Subtype.ext ((descend_eq_iff a b).mpr h))) (by
      constructor
      · intro u v
        induction u using Quotient.inductionOn with
        | _ a =>
          induction v using Quotient.inductionOn with
          | _ b =>
            intro h
            exact Quotient.sound ((descend_eq_iff a b).mp (congrArg Subtype.val h))
      · rintro ⟨c, hc⟩
        obtain ⟨a, ha⟩ := (splitAt_iff x c).mp hc
        exact ⟨Quotient.mk _ a, Subtype.ext ha⟩)

@[simp] theorem classEquiv_mk (a : Twist D x) :
    (classEquiv D x (Quotient.mk _ a)).val = descend a := rfl

/-- Reframe the same twisted fibre at `y` using the point `h⁻¹ : y ⟶ x`. -/
def reanchor (h : x ⟶ y) (a : Twist D x) : Twist D y :=
  (model a).ofFrame (inv h)

theorem reanchor_val (h : x ⟶ y) (a : Twist D x) (s : Γ) :
    (reanchor h a).val s = (D.act s).map (inv h) ≫ a.val s ≫ h := by
  have he : (reanchor h a).val s ≫ inv h = (D.act s).map (inv h) ≫ a.val s :=
    (model a).pull_arrow (inv h) s
  rw [← Category.assoc, ← he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- With `x = y`, this is the orbit formula `bₛ = h ∘ aₛ ∘ s(h)⁻¹` of Theorem 3.2. -/
theorem gauge_iff_reanchor (a : Twist D x) (b : Twist D y) :
    Gauge a b ↔ ∃ h : x ⟶ y, reanchor h a = b := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, Subtype.ext (funext fun s ↦ ?_)⟩
    rw [reanchor_val, hh s, ← Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
      (D.act s).map_id, Category.id_comp]
  · rintro ⟨h, rfl⟩
    refine ⟨h, fun s ↦ ?_⟩
    rw [reanchor_val, ← Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id,
      (D.act s).map_id, Category.id_comp]

@[simp] theorem descend_reanchor (h : x ⟶ y) (a : Twist D x) :
    descend (reanchor h a) = descend a := descend_ofFrame (model a) (inv h)

@[simp] theorem reanchor_inv (h : x ⟶ y) (a : Twist D x) :
    reanchor (inv h) (reanchor h a) = a := by
  apply Subtype.ext
  funext s
  simp only [reanchor_val, IsIso.inv_inv, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id, (D.act s).map_id, Category.id_comp]

def reanchorEquiv (D : StrictAction Γ C) (h : x ⟶ y) : Twist D x ≃ Twist D y where
  toFun := reanchor h
  invFun := reanchor (inv h)
  left_inv := reanchor_inv h
  right_inv b := by simpa only [IsIso.inv_inv] using reanchor_inv (inv h) b

/-- Transport the entire gauge quotient to another representative of the geometric orbit. -/
def changeAnchor (D : StrictAction Γ C) (h : x ⟶ y) :
    Quotient (gaugeSetoid D x) ≃ Quotient (gaugeSetoid D y) :=
  Quotient.congr (reanchorEquiv D h) (by
    intro a b
    change Gauge a b ↔ Gauge (reanchor h a) (reanchor h b)
    rw [← descend_eq_iff, ← descend_eq_iff, descend_reanchor, descend_reanchor])

@[simp] theorem changeAnchor_mk (h : x ⟶ y) (a : Twist D x) :
    changeAnchor D h (Quotient.mk _ a) = Quotient.mk _ (reanchor h a) := rfl

/-- The equivalence on classes is independent of the arrow chosen between the anchors. -/
theorem changeAnchor_independent (D : StrictAction Γ C) (h k : x ⟶ y) :
    changeAnchor D h = changeAnchor D k := by
  apply Equiv.ext
  intro u
  induction u using Quotient.inductionOn with
  | _ a =>
    rw [changeAnchor_mk, changeAnchor_mk]
    exact Quotient.sound ((descend_eq_iff _ _).mp
      ((descend_reanchor h a).trans (descend_reanchor k a).symm))

theorem classEquiv_changeAnchor (h : x ⟶ y) (u : Quotient (gaugeSetoid D x)) :
    (classEquiv D y (changeAnchor D h u)).val = (classEquiv D x u).val := by
  induction u using Quotient.inductionOn with
  | _ a => exact descend_reanchor h a

section Enumeration

variable (D) (x) [Fintype Γ] [DecidableEq Γ] [∀ s, Fintype (D.Arrow x s)]
  [∀ s, DecidableEq (D.Arrow x s)]

/-- Keep the original finite search. Attach its certificate to each accepted row. -/
def candidates : List (Twist D x) :=
  (enumerateCocycles (D.prodArrow x)).toList.attach.map fun f ↦
    ⟨f.val, (mem_enumerateCocycles _ _).mp (Finset.mem_toList.mp f.property)⟩

theorem mem_candidates (a : Twist D x) : a ∈ candidates D x := by
  have hm : a.val ∈ (enumerateCocycles (D.prodArrow x)).toList :=
    Finset.mem_toList.mpr ((mem_enumerateCocycles _ _).mpr a.property)
  exact List.mem_map.mpr ⟨⟨a.val, hm⟩, List.mem_attach _ _, Subtype.ext rfl⟩

/-- The unit row already lists the automorphisms, up to the identity functor comparison.
Search these arrows and check all squares, without an oracle for isomorphism. -/
@[instance_reducible]
def decideGauge : DecidableRel (Gauge (D := D) (x := x) (y := x)) := by
  letI : Fintype (x ⟶ x) := Fintype.ofEquiv (D.Arrow x 1)
    (((eqToIso D.one).app x).homFromEquiv (Z := x))
  intro a b
  unfold Gauge Intertwines
  infer_instance

variable {V I : Type} {F : Twist D x → Type} {W : ∀ a, F a → Type} [DecidableEq V]

attribute [local instance] decideGauge

/-- The unfiltered list of classes over one anchor, prior to any local arithmetic. -/
def orbitClasses : List (Classes D) :=
  (orbitReps Gauge (candidates D x)).map descend

theorem orbitClasses_nodup : (orbitClasses D x).Nodup := by
  unfold orbitClasses List.Nodup
  rw [List.pairwise_map]
  exact (orbitReps_pairwise Gauge (candidates D x)).imp
    (fun hab he ↦ hab ((descend_eq_iff _ _).mp he))

theorem mem_orbitClasses (c : Classes D) : c ∈ orbitClasses D x ↔ SplitAt x c := by
  rw [orbitClasses, List.mem_map, splitAt_iff]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb, hab⟩ := orbitReps_cover Gauge (gauge_equivalence D x)
      (candidates D x) (mem_candidates D x a)
    exact ⟨b, hb, ((descend_eq_iff a b).mpr hab).symm⟩

/-- Independently enumerating the arrows at isomorphic anchors changes only the order
of the list, even though the chosen cocycle representatives may be unrelated. -/
theorem orbitClasses_perm [∀ s, Fintype (D.Arrow y s)] [∀ s, DecidableEq (D.Arrow y s)]
    (h : x ⟶ y) : (orbitClasses D x).Perm (orbitClasses D y) := by
  apply (List.perm_ext_iff_of_nodup (orbitClasses_nodup D x) (orbitClasses_nodup D y)).mpr
  intro c
  rw [mem_orbitClasses, mem_orbitClasses]
  exact ⟨fun hc ↦ (splitAt_iff_arrow hc y).mpr ⟨inv h⟩,
    fun hc ↦ (splitAt_iff_arrow hc x).mpr ⟨h⟩⟩

/-- The only geometric input to this finite-list statement is the local test for a
predicate on torsor classes. Splitting, invariance and reflection for this list follow
from the groupoid classification. No choice of a trivialization of a class is required. -/
theorem integralForms_spec (atlas : ∀ a, PlaceData V (F a) (W a) I) (S : List V)
    (chosen : ∀ a, F a) (eligible : Classes D → Prop)
    (localTest : ∀ a, eligible (descend a) ↔ (atlas a).localCriterion S) :
    (integralForms Gauge (candidates D x) descend atlas S chosen).Nodup ∧
    ∀ c : Classes D, c ∈ integralForms Gauge (candidates D x) descend atlas S chosen ↔
      SplitAt x c ∧ eligible c := by
  refine ⟨integralForms_nodup _ _ _ _ _ _ (fun a b ↦ (descend_eq_iff a b).mp), ?_⟩
  apply mem_integralForms_iff Gauge (gauge_equivalence D x) (candidates D x) descend
    atlas S chosen (fun c ↦ SplitAt x c ∧ eligible c)
  · intro c hc
    obtain ⟨a, ha⟩ := (splitAt_iff x c).mp hc.1
    exact ⟨a, mem_candidates D x a, ha⟩
  · exact fun a b ↦ (descend_eq_iff a b).mpr
  · intro a _
    exact (and_iff_right ((splitAt_iff x _).mpr ⟨a, rfl⟩)).trans (localTest a)

end Enumeration

end
end Q478.Forms.TwistClasses
