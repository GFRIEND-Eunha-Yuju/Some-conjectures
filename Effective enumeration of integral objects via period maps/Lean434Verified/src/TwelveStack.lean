import TwelveDescent
import CoverFamilies

/-!
# The dyadic fibre of Bμ₂ on affine tests

We start with a functor of points with a simply transitive action wherever
it has a section. The only sheaf condition used below is the equalizer for
base changes of surjective étale affine maps. A local section determines
its transition by the unique transporter. We descend an equivariant map
between two such functors by identifying the transitions.
-/

noncomputable section

namespace Q478.Twelve.TwelveStack

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits QuadraticAlgebra
open TorsorAtlas KummerCover TwelveDescent
open Positive.Output.CoverFamilies (Family total induced induced_total)
open scoped TensorProduct

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

local notation "R" => DyadicInt

variable {A B C S T : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing S] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R S] [Algebra R T]

/-- The affine tests of a μ₂ pseudo-torsor. Local inhabitation is imposed separately. -/
structure Action where
  obj (A : Type) [CommRing A] [Algebra R A] : Type
  map : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
    (A →ₐ[R] B) → obj A → obj B
  map_id : ∀ {A : Type} [CommRing A] [Algebra R A] (x : obj A), map (AlgHom.id R A) x = x
  map_comp : ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (i : A →ₐ[R] B) (j : B →ₐ[R] C) (x : obj A),
    map j (map i x) = map (j.comp i) x
  act : ∀ {A : Type} [CommRing A] [Algebra R A], (u : A) → u ^ 2 = 1 → obj A → obj A
  one : ∀ {A : Type} [CommRing A] [Algebra R A] (x : obj A), act 1 (one_pow 2) x = x
  mul : ∀ {A : Type} [CommRing A] [Algebra R A] (u v : A) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (x : obj A), act (u * v) (by rw [mul_pow, hu, hv, one_mul]) x = act u hu (act v hv x)
  map_act : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (i : A →ₐ[R] B) (u : A) (hu : u ^ 2 = 1) (x : obj A),
    map i (act u hu x) = act (i u) (by rw [← map_pow, hu, map_one]) (map i x)
  principal : ∀ {A : Type} [CommRing A] [Algebra R A] (x y : obj A),
    ∃! u : A, ∃ hu : u ^ 2 = 1, act u hu x = y

abbrev left (T S : Type) [CommRing T] [CommRing S] [Algebra R T] [Algebra R S] :
    T →ₐ[R] T ⊗[R] S := Algebra.TensorProduct.includeLeft

abbrev right (T S : Type) [CommRing T] [CommRing S] [Algebra R T] [Algebra R S] :
    S →ₐ[R] T ⊗[R] S := Algebra.TensorProduct.includeRight

/-- Descent of sections along `Spec (T ⊗ S) → Spec T`, expressed on affine tests. -/
def Glues (P : Action) : Prop :=
  ∀ {S T : Type} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T],
    Etale (projection R S) → Surjective (projection R S) →
    ∀ w : P.obj (T ⊗[R] S),
      (∀ {B : Type} [CommRing B] [Algebra R B] (i j : T ⊗[R] S →ₐ[R] B),
        i.comp (left T S) = j.comp (left T S) → P.map i w = P.map j w) →
      ∃! z : P.obj T, P.map (left T S) z = w

namespace Action
variable (P : Action)

def diff (x y : P.obj A) : A := (P.principal x y).exists.choose

theorem diff_sq (x y : P.obj A) : P.diff x y ^ 2 = 1 :=
  (P.principal x y).exists.choose_spec.choose

theorem act_diff (x y : P.obj A) : P.act (P.diff x y) (P.diff_sq x y) x = y :=
  (P.principal x y).exists.choose_spec.choose_spec

theorem diff_eq (x y : P.obj A) {u : A} (hu : u ^ 2 = 1) (h : P.act u hu x = y) :
    P.diff x y = u := (P.principal x y).unique (P.principal x y).exists.choose_spec ⟨hu, h⟩

theorem diff_act (x : P.obj A) (u : A) (hu : u ^ 2 = 1) :
    P.diff x (P.act u hu x) = u := P.diff_eq _ _ hu rfl

theorem diff_inj (x : P.obj A) : Function.Injective (P.diff x) := by
  intro y z h
  exact (P.act_diff x y).symm.trans (by simp only [h, P.act_diff])

theorem diff_map (i : A →ₐ[R] B) (x y : P.obj A) :
    i (P.diff x y) = P.diff (P.map i x) (P.map i y) := by
  symm
  apply P.diff_eq _ _ (by rw [← map_pow, P.diff_sq, map_one])
  rw [← P.map_act i _ (P.diff_sq x y), P.act_diff]

theorem diff_mul (x y z : P.obj A) : P.diff x y * P.diff y z = P.diff x z := by
  rw [mul_comm]
  symm
  apply P.diff_eq _ _ (by rw [mul_pow, P.diff_sq, P.diff_sq, one_mul])
  rw [P.mul _ _ (P.diff_sq y z) (P.diff_sq x y), P.act_diff, P.act_diff]

private def transFrame (x y : P.obj A) : Frame A (1 : R) :=
  ⟨⟨P.diff x y, P.diff x y, by rw [← sq, P.diff_sq], by rw [← sq, P.diff_sq]⟩,
    (P.diff_sq x y).trans (map_one _).symm⟩

private theorem eval_trans (x : P.obj S) (i j : S →ₐ[R] A) :
    pairMap i j (P.diff (P.map (right S S) x) (P.map (left S S) x)) =
      P.diff (P.map j x) (P.map i x) := by
  rw [P.diff_map, P.map_comp, P.map_comp, pairMap, left, right,
    Algebra.TensorProduct.lift_comp_includeLeft, Algebra.TensorProduct.lift_comp_includeRight']

/-- The unique transporter from the second section to the first on the double overlap. -/
def transition (x : P.obj S) : Cocycle R S where
  arrow := P.transFrame (P.map (right S S) x) (P.map (left S S) x)
  law A _ _ i j k := by
    rw [mul_comm]
    exact (congrArg₂ (· * ·) (P.eval_trans x j k) (P.eval_trans x i j)).trans
      ((P.diff_mul _ _ _).trans (P.eval_trans x i k).symm)

theorem eval_transition (x : P.obj S) (i j : S →ₐ[R] A) :
    pairMap i j (P.transition x).arrow.unit = P.diff (P.map j x) (P.map i x) :=
  P.eval_trans x i j

end Action

/-- Natural equivariant equivalences on all test algebras. -/
structure EquivariantIso (P Q : Action) where
  app : ∀ (A : Type) [CommRing A] [Algebra R A], P.obj A ≃ Q.obj A
  natural : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (i : A →ₐ[R] B) (x : P.obj A), app B (P.map i x) = Q.map i (app A x)
  equivariant : ∀ {A : Type} [CommRing A] [Algebra R A] (u : A) (hu : u ^ 2 = 1)
    (x : P.obj A), app A (P.act u hu x) = Q.act u hu (app A x)

variable {P Q D : Action}

namespace EquivariantIso

def refl (P : Action) : EquivariantIso P P := ⟨fun _ ↦ Equiv.refl _, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

def symm (e : EquivariantIso P Q) : EquivariantIso Q P where
  app A _ _ := (e.app A).symm
  natural i x := by
    apply (e.app _).injective
    rw [Equiv.apply_symm_apply, e.natural, Equiv.apply_symm_apply]
  equivariant u hu x := by
    apply (e.app _).injective
    rw [Equiv.apply_symm_apply, e.equivariant, Equiv.apply_symm_apply]

def trans (e : EquivariantIso P Q) (d : EquivariantIso Q D) : EquivariantIso P D where
  app A _ _ := (e.app A).trans (d.app A)
  natural i x := by simp only [Equiv.trans_apply, e.natural, d.natural]
  equivariant u hu x := by simp only [Equiv.trans_apply, e.equivariant, d.equivariant]

theorem transition (e : EquivariantIso P Q) (x : P.obj S) :
    P.transition x = Q.transition (e.app S x) := by
  apply Cocycle.ext
  apply Frame.ext
  apply Units.ext
  change P.diff (P.map (right S S) x) (P.map (left S S) x) =
    Q.diff (Q.map (right S S) _) (Q.map (left S S) _)
  rw [← e.natural, ← e.natural]
  symm
  apply Q.diff_eq _ _ (P.diff_sq _ _)
  rw [← e.equivariant, P.act_diff]

end EquivariantIso

/-- The two local coordinates agree after every simultaneous base change. -/
def Related (x : P.obj S) (y : Q.obj S) (p : P.obj T) (q : Q.obj T) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra R B] (i : S →ₐ[R] B) (j : T →ₐ[R] B),
    P.diff (P.map i x) (P.map j p) = Q.diff (Q.map i y) (Q.map j q)

variable {x : P.obj S} {y : Q.obj S} {p : P.obj T} {q : Q.obj T}

theorem Related.symm (h : Related x y p q) : Related y x q p := fun i j ↦ (h i j).symm

theorem Related.map (h : Related x y p q) (f : T →ₐ[R] A) :
    Related x y (P.map f p) (Q.map f q) := by
  intro B _ _ i j
  rw [P.map_comp, Q.map_comp, h]

theorem Related.act (h : Related x y p q) (u : T) (hu : u ^ 2 = 1) :
    Related x y (P.act u hu p) (Q.act u hu q) := by
  intro B _ _ i j
  rw [P.map_act, Q.map_act, ← P.diff_mul _ (P.map j p), ← Q.diff_mul _ (Q.map j q),
    P.diff_act, Q.diff_act, h]

/-- A local identification with matching transition descends uniquely at every test. -/
theorem related_unique (hQ : Glues Q) (he : Etale (projection R S))
    (hs : Surjective (projection R S)) (h : P.transition x = Q.transition y) (p : P.obj T) :
    ∃! q : Q.obj T, Related x y p q := by
  let l := left T S
  let r := right T S
  let w := Q.act _ (P.diff_sq (P.map r x) (P.map l p)) (Q.map r y)
  have hw {B : Type} [CommRing B] [Algebra R B] (k : T ⊗[R] S →ₐ[R] B) :
      Q.diff (Q.map (k.comp r) y) (Q.map k w) =
        P.diff (P.map (k.comp r) x) (P.map (k.comp l) p) := by
    unfold w
    rw [← Q.map_comp, ← P.map_comp, ← P.map_comp, ← Q.diff_map, ← P.diff_map, Q.diff_act]
  have hgl := hQ he hs w (by
    intro B _ _ k m hkm
    change k.comp l = m.comp l at hkm
    apply Q.diff_inj (Q.map (k.comp r) y)
    rw [hw, ← Q.diff_mul _ (Q.map (m.comp r) y), hw,
      ← Q.eval_transition, ← h, P.eval_transition, P.diff_mul, hkm])
  obtain ⟨q, hq, hu⟩ := hgl
  refine ⟨q, ?_, ?_⟩
  · intro B _ _ i j
    let k := Algebra.TensorProduct.lift j i (fun _ _ ↦ Commute.all _ _)
    have hk := hw k
    rw [← hq, Q.map_comp, show k.comp r = i from Algebra.TensorProduct.lift_comp_includeRight' _ _ _,
      show k.comp l = j from Algebra.TensorProduct.lift_comp_includeLeft _ _ _] at hk
    exact hk.symm
  · intro z hz
    apply hu
    apply Q.diff_inj (Q.map r y)
    exact (hz r l).symm.trans (Q.diff_act _ _ _).symm

/-- Descent of an equivariant isomorphism, with no representability input. -/
theorem descend_iso (hP : Glues P) (hQ : Glues Q) (he : Etale (projection R S))
    (hs : Surjective (projection R S)) (h : P.transition x = Q.transition y) :
    Nonempty (EquivariantIso P Q) := by
  have ex {T : Type} [CommRing T] [Algebra R T] (p : P.obj T) := related_unique hQ he hs h p
  have ey {T : Type} [CommRing T] [Algebra R T] (q : Q.obj T) := related_unique hP he hs h.symm q
  let e (T : Type) [CommRing T] [Algebra R T] : P.obj T ≃ Q.obj T := {
    toFun := fun p ↦ (ex p).exists.choose
    invFun := fun q ↦ (ey q).exists.choose
    left_inv := fun p ↦ (ey _).unique (ey _).exists.choose_spec (Related.symm (ex p).exists.choose_spec)
    right_inv := fun q ↦ (ex _).unique (ex _).exists.choose_spec (Related.symm (ey q).exists.choose_spec) }
  have rel {T : Type} [CommRing T] [Algebra R T] (p : P.obj T) : Related x y p (e T p) :=
    (ex p).exists.choose_spec
  exact ⟨e, fun i p ↦ (ex _).unique (rel _) (Related.map (rel p) i),
    fun u hu p ↦ (ex _).unique (rel _) (Related.act (rel p) u hu)⟩

/-! ## The Kummer functor and its sheaf condition -/

def roots (a : Rˣ) : Action where
  obj A _ _ := KummerAlg (a : R) →ₐ[R] A
  map i f := i.comp f
  map_id _ := rfl
  map_comp _ _ _ := rfl
  act := muTwoAct
  one := muTwoAct_one
  mul := muTwoAct_mul
  map_act := muTwoAct_natural
  principal := kummer_simply_transitive a.isUnit

private def atRoot {a : Rˣ} (z : A) (hz : z ^ 2 = algebraMap R A (a : R)) :
    KummerAlg (a : R) →ₐ[R] A :=
  QuadraticAlgebra.lift ⟨z, by rw [← sq, hz, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩

private theorem atRoot_omega {a : Rˣ} (z : A) (hz : z ^ 2 = algebraMap R A (a : R)) :
    atRoot (a := a) z hz ω = z := by simp [atRoot]

/-- Gluing comes from the faithfully flat equalizer applied to the coordinate of a root. -/
theorem roots_glue (a : Rˣ) : Glues (roots a) := by
  intro S T _ _ _ _ he hs w hw
  let := faithfullyFlat S he hs
  let B := T ⊗[R] S
  let : Module.FaithfullyFlat T B := by unfold B; infer_instance
  change KummerAlg (a : R) →ₐ[R] B at w
  let i : B →ₐ[T] B ⊗[T] B := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[T] B ⊗[T] B := Algebra.TensorProduct.includeRight
  have h : ∃ z : T, algebraMap T B z = w ω := by
    apply (Algebra.IsEffective.of_faithfullyFlat T B (w ω)).mp
    change i (w ω) - j (w ω) = 0
    apply sub_eq_zero.mpr
    have hh := hw (i.restrictScalars R) (j.restrictScalars R) (by
      apply AlgHom.ext
      intro t
      exact (i.commutes t).trans (j.commutes t).symm)
    exact DFunLike.congr_fun (show (i.restrictScalars R).comp w = (j.restrictScalars R).comp w from hh) ω
  obtain ⟨z, hz⟩ := h
  have hinj := FaithfulSMul.algebraMap_injective T B
  have hsq : z ^ 2 = algebraMap R T (a : R) := by
    apply hinj
    rw [map_pow, hz, kummer_point_sq, IsScalarTower.algebraMap_apply R T B]
  refine ⟨atRoot (a := a) z hsq, ?_, ?_⟩
  · apply QuadraticAlgebra.algHom_ext
    change algebraMap T B (atRoot (a := a) z hsq ω) = _
    rw [atRoot_omega, hz]
  · intro v hv
    change KummerAlg (a : R) →ₐ[R] T at v
    apply QuadraticAlgebra.algHom_ext
    rw [atRoot_omega]
    apply hinj
    rw [hz]
    exact DFunLike.congr_fun (show (left T S).comp v = w from hv) ω

/-- A frame is precisely a point of the represented functor. -/
def framePoint {a : Rˣ} (u : Frame S (a : R)) : (roots a).obj S :=
  atRoot (a := a) (u.unit : S) u.sq

theorem transition_frame {a : Rˣ} (u : Frame S (a : R)) :
    (roots a).transition (framePoint (a := a) u) = u.cocycle := by
  apply Cocycle.ext
  apply Frame.ext
  apply Units.ext
  let f := atRoot (a := a) (u.unit : S) u.sq
  let l := left S S
  let r := right S S
  change (roots a).diff (r.comp f) (l.comp f) = (overlap R u.unit : S ⊗[R] S)
  have hsq : (overlap R u.unit : S ⊗[R] S) ^ 2 = 1 := congrArg Units.val (overlap_sq u)
  apply (roots a).diff_eq _ _ hsq
  apply QuadraticAlgebra.algHom_ext
  change muTwoAct _ hsq (r.comp f) ω = l (f ω)
  rw [muTwoAct_omega, AlgHom.comp_apply, show f ω = (u.unit : S) from atRoot_omega _ u.sq]
  exact congrArg Units.val (div_mul_cancel (image l u.unit) (image r u.unit))

/-- Recover a finite étale representing algebra from a section on any surjective
étale affine cover. The same frame realizes the actual transition on that cover. -/
theorem represent (hP : Glues P) (he : Etale (projection R S))
    (hs : Surjective (projection R S)) (x : P.obj S) :
    ∃ a : Rˣ, ∃ u : Frame S (a : R), P.transition x = u.cocycle ∧
      FiniteEtaleCover R (KummerAlg (a : R)) ∧ Nonempty (EquivariantIso P (roots a)) := by
  let := faithfullyFlat S he hs
  obtain ⟨a, u, hfin, _, hc, _⟩ := TorsorDescent.dyadic_descent (P.transition x)
  exact ⟨a, u, hc, hfin, descend_iso hP (roots_glue a) he hs (hc.trans (transition_frame u).symm)⟩

/-! ## Jointly surjective families, including non-affine members -/

/-- The finite disjoint union part of the sheaf condition. -/
def DisjointGlue (P : Action) : Prop :=
  ∀ {I : Type} [Finite I] (A : I → Type) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (s : ∀ i, P.obj (A i)), ∃ z : P.obj (∀ i, A i), ∀ i, P.map (Pi.evalAlgHom R A i) z = s i

theorem roots_disjoint (a : Rˣ) : DisjointGlue (roots a) := by
  intro I _ A _ _ s
  change ∀ i, KummerAlg (a : R) →ₐ[R] A i at s
  exact ⟨AlgHom.pi s, fun i ↦ rfl⟩

/-- A section on a possibly non-affine scheme, evaluated on its affine tests. -/
structure Section (P : Action) {X : Scheme.{0}} (f : X ⟶ Base) where
  atTest : ∀ {A : Type} [CommRing A] [Algebra R A], Test f A → P.obj A
  natural : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (v : Test f A) (i : A →ₐ[R] B), atTest (pre v i) = P.map i (atTest v)

variable {U V : Family Base}

/-- Independent choices of sections, one on each member. No agreement on overlaps. -/
abbrev Charts (P : Action) (U : Family Base) := ∀ i, Section P (U.f i)

def restrictCharts (s : Charts P U) (r : V ⟶ U) : Charts P V := fun i ↦ {
  atTest := fun v ↦ (s (r.s₀ i)).atTest (post (r.h₀ i) (r.w₀ i) v)
  natural := by
    intro A B _ _ _ _ v j
    have h : post (r.h₀ i) (r.w₀ i) (pre v j) = pre (post (r.h₀ i) (r.w₀ i) v) j :=
      Subtype.ext (Category.assoc _ _ _)
    rw [h, Section.natural] }

/-- Pass from sections on individual members of an arbitrary covering family
 to a section over an affine étale surjection factoring through its coproduct.
Only finite disjoint unions are needed, by quasi-compactness of the base. -/
theorem affine_section (hd : DisjointGlue P) (s : Charts P U) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Test (total U) S),
      Etale (projection R S) ∧ Surjective (projection R S) ∧ Nonempty (P.obj S) := by
  let : QuasiCompactCover U.toPreZeroHypercover :=
    .of_isOpenMap (𝒰 := U) (fun i ↦ (U.f i).isOpenMap)
  obtain ⟨W, r, hfin, _⟩ := QuasiCompactCover.exists_hom.{0,0} U
  let : Finite W.I₀ := hfin
  let (i : W.I₀) : Algebra R (W.X i) := (Spec.preimage (W.f i)).hom.toAlgebra
  have hover (i : W.I₀) : W.f i = projection R (W.X i) := (Spec.map_preimage _).symm
  let t := restrictCharts s r
  let z (i : W.I₀) : P.obj (W.X i) := (t i).atTest ⟨𝟙 _, by rw [Category.id_comp]; exact hover i⟩
  obtain ⟨w, _⟩ := hd (fun i ↦ W.X i) z
  let A := ∀ i, W.X i
  let p : Spec (.of A) ⟶ ∐ W.cover.X := inv (sigmaSpec W.X)
  have hp : p ≫ total W.cover = projection R A := by
    rw [← cancel_epi (sigmaSpec W.X), ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    apply Sigma.hom_ext
    intro i
    rw [total, Sigma.ι_comp_desc]
    refine (hover i).trans ((spec_over (Pi.evalAlgHom R (fun i ↦ W.X i) i)).symm.trans ?_)
    exact (ι_sigmaSpec_assoc W.X i (projection R A)).symm
  refine ⟨A, _, _, ⟨p ≫ induced r, by rw [Category.assoc, induced_total, hp]⟩, ?_, ?_, ⟨w⟩⟩
  · rw [← hp]; unfold p; infer_instance
  · rw [← hp]; unfold p; infer_instance

/-- Local sections survive further refinement. In particular any other family
can be used after intersecting with the given one. -/
theorem common_section (hd : DisjointGlue P) (s : Charts P U) (V : Family Base) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Test (total U) S)
      (_ : Test (total V) S), Etale (projection R S) ∧ Surjective (projection R S) ∧
        Nonempty (P.obj S) := by
  let l := Positive.Output.CoverFamilies.left U V
  let r := Positive.Output.CoverFamilies.right U V
  obtain ⟨A, _, _, v, he, hs, h⟩ := affine_section hd (restrictCharts s l)
  exact ⟨A, _, _, post (induced l) (induced_total l) v,
    post (induced r) (induced_total r) v, he, hs, h⟩

/-- The affine-test description of a locally trivial μ₂ torsor. No algebra,
coefficient, descent arrow or preferred trivializing chart is part of an object. -/
structure Torsor where
  action : Action
  glues : Glues action
  disjoint : DisjointGlue action
  locally : ∃ U : Family Base, Nonempty (Charts action U)

private def tautological (a : Rˣ) : Section (roots a) (projection R (KummerAlg (a : R))) where
  atTest x := Spec.homEquivAlgHom x
  natural := by
    intro A B _ _ _ _ x i
    obtain ⟨j, rfl⟩ := test_surjective x
    have h : pre (asTest j) i = asTest (i.comp j) := Subtype.ext (spec_comp j i)
    rw [h]
    change Spec.homEquivAlgHom (Spec.homEquivAlgHom.symm (i.comp j)) =
      i.comp (Spec.homEquivAlgHom (Spec.homEquivAlgHom.symm j))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The represented torsor with its tautological local section. -/
def kummer (a : Rˣ) : Torsor where
  action := roots a
  glues := roots_glue a
  disjoint := roots_disjoint a
  locally := by
    have h := finiteEtaleCover dyadic_two_isUnit a.isUnit
    let := h.2.2
    exact ⟨(projection R (KummerAlg (a : R))).cover h.2.1, ⟨fun _ ↦ tautological a⟩⟩

theorem Torsor.representable (F : Torsor) :
    ∃ a : Rˣ, FiniteEtaleCover R (KummerAlg (a : R)) ∧
      Nonempty (EquivariantIso F.action (roots a)) := by
  obtain ⟨U, ⟨s⟩⟩ := F.locally
  obtain ⟨A, _, _, _, he, hs, ⟨x⟩⟩ := affine_section F.disjoint s
  obtain ⟨a, _, _, hf, hi⟩ := represent F.glues he hs x
  exact ⟨a, hf, hi⟩

/-! ## Classification by equivariant isomorphism -/

private theorem point_frame {a : Rˣ} (x : (roots a).obj S) :
    ∃ u : Frame S (a : R), x = framePoint (a := a) u := by
  change KummerAlg (a : R) →ₐ[R] S at x
  have h : IsUnit (x ω ^ 2) := (kummer_point_sq x).symm ▸ a.isUnit.map (algebraMap R S)
  let w := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp h
  let u : Frame S (a : R) := ⟨w.unit, kummer_point_sq x⟩
  refine ⟨u, ?_⟩
  apply QuadraticAlgebra.algHom_ext
  exact (atRoot_omega (a := a) (u.unit : S) u.sq).symm

theorem invariant_roots [Module.FaithfullyFlat R S] {a : Rˣ} (x : (roots a).obj S) :
    invariant ((roots a).transition x) = (a : UnitSquareClasses) := by
  obtain ⟨u, rfl⟩ := point_frame x
  rw [transition_frame, invariant_frame a]

private theorem iso_of_kummer {a b : Rˣ} (h : KummerIso (a : R) b) :
    Nonempty (EquivariantIso (roots a) (roots b)) := by
  obtain ⟨e, he⟩ := h.symm
  let E (A : Type) [CommRing A] [Algebra R A] : (roots a).obj A ≃ (roots b).obj A := {
    toFun := fun f ↦ f.comp e.toAlgHom
    invFun := fun g ↦ g.comp e.symm.toAlgHom
    left_inv := by
      intro f
      change KummerAlg (a : R) →ₐ[R] A at f
      apply AlgHom.ext
      intro t
      exact congrArg (f : KummerAlg (a : R) →ₐ[R] A) (e.apply_symm_apply t)
    right_inv := by
      intro g
      change KummerAlg (b : R) →ₐ[R] A at g
      apply AlgHom.ext
      intro t
      exact congrArg (g : KummerAlg (b : R) →ₐ[R] A) (e.symm_apply_apply t) }
  exact ⟨E, fun _ _ ↦ rfl, fun u hu f ↦ he _ u hu f⟩

/-- Equivalence of the root functors detects exactly the square class. -/
theorem roots_iso_iff (a b : Rˣ) : Nonempty (EquivariantIso (roots a) (roots b)) ↔
    (a : UnitSquareClasses) = (b : UnitSquareClasses) := by
  constructor
  · rintro ⟨e⟩
    let := splitting_algebra.2.2
    let x := framePoint (a := a) (integralFrame a)
    exact (invariant_roots x).symm.trans ((congrArg invariant (e.transition x)).trans
      (invariant_roots _))
  · intro h
    apply iso_of_kummer
    rw [kummerIso_iff_unit]
    obtain ⟨w, hw⟩ := (unitSquareClasses_eq_iff _ _).mp h
    refine ⟨w, ?_⟩
    rw [← Subtype.val_inj, Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact hw

def Torsor.squareClass (F : Torsor) : UnitSquareClasses := (F.representable.choose : UnitSquareClasses)

theorem Torsor.squareClass_eq (F : Torsor) {a : Rˣ}
    (h : Nonempty (EquivariantIso F.action (roots a))) : F.squareClass = (a : UnitSquareClasses) := by
  obtain ⟨e⟩ := F.representable.choose_spec.2
  obtain ⟨d⟩ := h
  exact (roots_iso_iff _ _).mp ⟨e.symm.trans d⟩

/-- The square class is read from *any* local point over a faithfully flat algebra. -/
theorem Torsor.squareClass_transition (F : Torsor) [Module.FaithfullyFlat R S]
    (x : F.action.obj S) : F.squareClass = invariant (F.action.transition x) := by
  obtain ⟨e⟩ := F.representable.choose_spec.2
  rw [e.transition, invariant_roots]
  rfl

theorem Torsor.iso_iff (F G : Torsor) : Nonempty (EquivariantIso F.action G.action) ↔
    F.squareClass = G.squareClass := by
  obtain ⟨e⟩ := F.representable.choose_spec.2
  obtain ⟨d⟩ := G.representable.choose_spec.2
  constructor
  · rintro ⟨i⟩
    exact (roots_iso_iff _ _).mp ⟨(e.symm.trans i).trans d⟩
  · intro h
    obtain ⟨i⟩ := (roots_iso_iff F.representable.choose G.representable.choose).mpr h
    exact ⟨(e.trans i).trans d.symm⟩

theorem kummer_class (a : Rˣ) : (kummer a).squareClass = (a : UnitSquareClasses) :=
  (kummer a).squareClass_eq ⟨EquivariantIso.refl _⟩

def torsorSetoid : Setoid Torsor where
  r F G := Nonempty (EquivariantIso F.action G.action)
  iseqv := ⟨fun _ ↦ ⟨EquivariantIso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨d⟩ ↦ ⟨e.trans d⟩⟩

abbrev TorsorClasses := Quotient torsorSetoid

def torsorEquiv : TorsorClasses ≃ UnitSquareClasses := by
  refine Equiv.ofBijective (Quotient.lift Torsor.squareClass
    (fun F G h ↦ (F.iso_iff G).mp h)) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun F G h ↦ Quotient.sound ((F.iso_iff G).mpr h)
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨Quotient.mk _ (kummer a), kummer_class a⟩

theorem four_torsors : Nat.card TorsorClasses = 4 := by
  rw [Nat.card_congr (torsorEquiv.trans cocycleClassesEquiv.symm), cocycleClasses_card]

/-! ## The integral Legendre point times Bμ₂ -/

abbrev StackPair := TorsorRefinement.Point × Torsor

def Isomorphic (X Y : StackPair) : Prop :=
  X.1 = Y.1 ∧ Nonempty (EquivariantIso X.2.action Y.2.action)

def integralValue (X : StackPair) : IntegralClasses := (X.1, X.2.squareClass)

theorem isomorphic_iff (X Y : StackPair) : Isomorphic X Y ↔ integralValue X = integralValue Y := by
  rw [Isomorphic, Torsor.iso_iff, integralValue, integralValue, Prod.mk.injEq]

def stackSetoid : Setoid StackPair where
  r := Isomorphic
  iseqv := ⟨fun X ↦ (isomorphic_iff X X).mpr rfl,
    fun {X Y} h ↦ (isomorphic_iff Y X).mpr ((isomorphic_iff X Y).mp h).symm,
    fun {X Y Z} h k ↦ (isomorphic_iff X Z).mpr
      (((isomorphic_iff X Y).mp h).trans ((isomorphic_iff Y Z).mp k))⟩

abbrev StackClasses := Quotient stackSetoid

def stackClass (X : StackPair) : StackClasses := Quotient.mk stackSetoid X

theorem stackClass_iff (X Y : StackPair) : stackClass X = stackClass Y ↔ Isomorphic X Y :=
  @Quotient.eq _ stackSetoid X Y

/-- A list entry carries the actual functor of roots of its integral equation. -/
def entry (p : AffineEntry) : StackPair :=
  let h := integral_listed_valid p.val.1 p.val.2 p.property
  (h.1.choose, kummer h.2.1.choose)

theorem entry_value (p : AffineEntry) : integralValue (entry p) = listedClass p :=
  Prod.ext rfl (kummer_class _)

def stackIntegralEquiv : StackClasses ≃ IntegralClasses := by
  refine Equiv.ofBijective (Quotient.lift integralValue
    (fun X Y h ↦ (isomorphic_iff X Y).mp h)) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun X Y h ↦ (stackClass_iff X Y).mpr ((isomorphic_iff X Y).mpr h)
  · intro v
    obtain ⟨p, rfl⟩ := listedClass_bijective.surjective v
    exact ⟨stackClass (entry p), entry_value p⟩

def descentEquiv : StackClasses ≃ TwelveDescent.Classes :=
  stackIntegralEquiv.trans TwelveDescent.integralEquiv.symm

/-- From the chosen point on an étale refinement to a scheme arrow on its fibre product. -/
def presentation (X : StackPair) (he : Etale (projection R S)) (hs : Surjective (projection R S))
    (x : X.2.action.obj S) : Presentation where
  X := Spec (.of S)
  f := projection R S
  etale := he
  surj := hs
  chart := projection R S ≫ spec X.1
  chart_base := by
    rw [Category.assoc, spec_over, show projection R R = 𝟙 Base from Spec.map_id _, Category.comp_id]
  chart_overlap := pullback.condition_assoc _
  datum := affineDatum (X.2.action.transition x)

/-- The quotient comparison is induced by the geometric arrow from the transporter,
independently of the local point and of the choice of covering algebra. -/
theorem descentEquiv_eq (X : StackPair) (he : Etale (projection R S))
    (hs : Surjective (projection R S)) (x : X.2.action.obj S) :
    descentEquiv (stackClass X) = classOf (presentation X he hs x) := by
  let := faithfullyFlat S he hs
  apply TwelveDescent.integralEquiv.injective
  rw [descentEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  change integralValue X = value (presentation X he hs x)
  rw [value_eq _ (asTest (AlgHom.id R S))]
  have hp : (presentation X he hs x).point = X.1 :=
    (presentation X he hs x).descend.unique (presentation X he hs x).point_spec rfl
  rw [hp]
  change integralValue X = (X.1, invariant ((affineDatum (X.2.action.transition x)).read _))
  rw [read_affine, TorsorRefinement.pull_id]
  exact Prod.ext rfl (X.2.squareClass_transition x)

/-- Any jointly covering étale family admits a common affine refinement with the
trivializing charts, carrying a representative of the same descent class. -/
theorem on_family (X : StackPair) (V : Family Base) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Test (total V) S)
      (he : Etale (projection R S)) (hs : Surjective (projection R S)) (x : X.2.action.obj S),
      descentEquiv (stackClass X) = classOf (presentation X he hs x) := by
  obtain ⟨U, ⟨s⟩⟩ := X.2.locally
  obtain ⟨A, _, _, _, v, he, hs, ⟨x⟩⟩ := common_section X.2.disjoint s V
  exact ⟨A, _, _, v, he, hs, x, descentEquiv_eq X he hs x⟩

def listedStack (p : AffineEntry) := stackClass (entry p)

theorem descentEquiv_listed (p : AffineEntry) :
    descentEquiv (listedStack p) = TwelveDescent.listed p := by
  apply TwelveDescent.integralEquiv.injective
  rw [descentEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  change integralValue (entry p) = value (present (listedAtlasPair p))
  rw [entry_value, value_present]
  exact (atlasIntegralEquiv_listed p).symm

theorem listedStack_bijective : Function.Bijective listedStack := by
  have h : listedStack = descentEquiv.symm ∘ TwelveDescent.listed := by
    ext p
    exact (descentEquiv.eq_symm_apply).mpr (descentEquiv_listed p)
  rw [h]
  exact descentEquiv.symm.bijective.comp TwelveDescent.listed_bijective

theorem exactly_once (X : StackPair) : ∃! p : AffineEntry, Isomorphic (entry p) X :=
  (existsUnique_congr fun p ↦ stackClass_iff (entry p) X).mp
    (((Function.bijective_iff_existsUnique _).mp listedStack_bijective) (stackClass X))

/-- The four torsors and the twelve pairs, with the same list and the same generic
classes as the quotient by actual equivariant algebra isomorphisms over ℚ. -/
theorem twelve_stack :
    Nat.card TorsorClasses = 4 ∧ Nat.card StackClasses = 12 ∧ Function.Bijective listedStack ∧
    (∀ p, TwelveDescent.affineEquiv (descentEquiv (listedStack p)) = listedAffineClass p) ∧
    ∀ X : StackPair, ∃! p : AffineEntry, Isomorphic (entry p) X := by
  refine ⟨four_torsors, (Nat.card_congr descentEquiv).trans TwelveDescent.twelve_descent.1,
    listedStack_bijective, ?_, exactly_once⟩
  intro p
  rw [descentEquiv_listed, TwelveDescent.listed_eq]

/-! ## The groupoid and its stabilizers -/

@[ext] theorem EquivariantIso.ext {e d : EquivariantIso P Q}
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] (x : P.obj A), e.app A x = d.app A x) :
    e = d := by
  have ha : e.app = d.app := by
    funext A _ _
    exact Equiv.ext (h A)
  cases e
  cases d
  cases ha
  rfl

/-- Retain the arrows in the fibre of Bμ₂ over the dyadic base. -/
instance torsorGroupoid : Groupoid.{1} Torsor where
  Hom F G := EquivariantIso F.action G.action
  id _ := EquivariantIso.refl _
  comp e d := e.trans d
  id_comp _ := EquivariantIso.ext fun _ _ _ _ ↦ rfl
  comp_id _ := EquivariantIso.ext fun _ _ _ _ ↦ rfl
  assoc _ _ _ := EquivariantIso.ext fun _ _ _ _ ↦ rfl
  inv e := e.symm
  inv_comp e := EquivariantIso.ext fun A _ _ x ↦ (e.app A).apply_symm_apply x
  comp_inv e := EquivariantIso.ext fun A _ _ x ↦ (e.app A).symm_apply_apply x

theorem iso_class_iff (F G : Torsor) : Nonempty (F ≅ G) ↔ F.squareClass = G.squareClass := by
  rw [← F.iso_iff G]
  exact ⟨fun ⟨i⟩ ↦ ⟨i.hom⟩, fun ⟨e⟩ ↦ ⟨asIso (show F ⟶ G from e)⟩⟩

/-- A global section of μ₂ acts on every test algebra. -/
abbrev Sign := {u : R // u ^ 2 = 1}

private theorem act_comm (P : Action) (u v : A) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) (x : P.obj A) :
    P.act u hu (P.act v hv x) = P.act v hv (P.act u hu x) := by
  apply P.diff_inj x
  rw [← P.mul, ← P.mul, P.diff_act, P.diff_act, mul_comm u v]

private theorem sign_sq (A : Type) [CommRing A] [Algebra R A] (u : Sign) :
    algebraMap R A (u : R) ^ 2 = 1 := by rw [← map_pow, u.property, map_one]

def translationIso (P : Action) (u : Sign) : EquivariantIso P P where
  app A _ _ :=
    let h : Function.Involutive (P.act _ (sign_sq A u)) := by
      intro x
      apply P.diff_inj x
      rw [← P.mul, P.diff_act, ← sq, sign_sq, P.diff_eq x x (one_pow 2) (P.one x)]
    h.toPerm
  natural i x := by
    change P.act _ (sign_sq _ u) (P.map i x) = P.map i (P.act _ (sign_sq _ u) x)
    apply P.diff_inj (P.map i x)
    rw [P.map_act, P.diff_act, P.diff_act, AlgHom.commutes]
  equivariant v hv x := act_comm P _ _ (sign_sq _ u) hv x

/-- The translation attached to an automorphism is independent of the test point. -/
private theorem same_translation (e : EquivariantIso P P) (x y : P.obj A) :
    P.diff x (e.app A x) = P.diff y (e.app A y) := by
  symm
  apply P.diff_eq _ _ (P.diff_sq _ _)
  calc
    _ = P.act _ (P.diff_sq x (e.app A x)) (P.act _ (P.diff_sq x y) x) := by rw [P.act_diff]
    _ = _ := by rw [act_comm, P.act_diff, ← e.equivariant, P.act_diff]

private theorem map_translation (e : EquivariantIso P P) (i : S →ₐ[R] A) (x : P.obj S)
    (y : P.obj A) : i (P.diff x (e.app S x)) = P.diff y (e.app A y) := by
  rw [P.diff_map, ← e.natural, same_translation e _ y]

/-- The transporter of a local point to its image under an automorphism
 descends through the faithfully flat equalizer, and determines the entire arrow. -/
theorem automorphism_unique (F : Torsor) (e : EquivariantIso F.action F.action) :
    ∃! u : Sign, translationIso F.action u = e := by
  obtain ⟨U, ⟨s⟩⟩ := F.locally
  obtain ⟨S, _, _, _, he, hs, ⟨x⟩⟩ := affine_section F.disjoint s
  let := faithfullyFlat S he hs
  let w := F.action.diff x (e.app S x)
  have hex : ∃ u : R, algebraMap R S u = w := by
    apply (Algebra.IsEffective.of_faithfullyFlat R S w).mp
    change left S S w - right S S w = 0
    apply sub_eq_zero.mpr
    let y := F.action.map (right S S) x
    exact (map_translation e (left S S) x y).trans (map_translation e (right S S) x y).symm
  obtain ⟨u, hu⟩ := hex
  have hinj := FaithfulSMul.algebraMap_injective R S
  have hsq : u ^ 2 = 1 := by
    apply hinj
    rw [map_pow, hu, map_one]
    exact F.action.diff_sq _ _
  refine ⟨⟨u, hsq⟩, ?_, ?_⟩
  · apply EquivariantIso.ext
    intro A _ _ y
    apply F.action.diff_inj y
    change F.action.diff y (F.action.act _ (sign_sq A ⟨u, hsq⟩) y) = _
    rw [F.action.diff_act]
    let : Module.FaithfullyFlat A (A ⊗[R] S) := inferInstance
    apply FaithfulSMul.algebraMap_injective A (A ⊗[R] S)
    change left A S (algebraMap R A u) = left A S (F.action.diff y (e.app A y))
    rw [AlgHom.commutes, ← (right A S).commutes, hu]
    let z := F.action.map (left A S) y
    exact (map_translation e (right A S) x z).trans (map_translation e (left A S) y z).symm
  · intro v hv
    apply Subtype.ext
    apply hinj
    change algebraMap R S v.val = algebraMap R S u
    rw [hu]
    unfold w
    rw [← hv]
    exact (F.action.diff_act x _ (sign_sq S v)).symm

/-- An explicit parametrization of all automorphisms by μ₂(R). -/
def stabilizerEquiv (F : Torsor) : Sign ≃ (F ⟶ F) :=
  Equiv.ofBijective (translationIso F.action)
    ((Function.bijective_iff_existsUnique _).mpr (automorphism_unique F))

theorem two_automorphisms (F : Torsor) : Nat.card (F ⟶ F) = 2 := by
  let f : Bool → Sign := fun b ↦ if b then ⟨1, one_pow 2⟩ else ⟨-1, by simp⟩
  have hb : Function.Bijective f := by
    constructor
    · intro b c h
      have h' := congrArg (fun u : Sign ↦ ((u.val : R) : ℚ)) h
      cases b <;> cases c <;> first | rfl | norm_num [f] at h'
    · intro u
      rcases sq_eq_one_iff.mp u.property with h | h
      · exact ⟨true, Subtype.ext h.symm⟩
      · exact ⟨false, Subtype.ext h.symm⟩
  rw [← Nat.card_congr (stabilizerEquiv F), ← Nat.card_congr (Equiv.ofBijective f hb)]
  simp

/-- Integral points of the Legendre chart form a discrete factor. -/
abbrev Fibre := Discrete TorsorRefinement.Point × Torsor

def asObject (X : StackPair) : Fibre := (Discrete.mk X.1, X.2)

theorem fibre_iso_iff (X Y : StackPair) : Nonempty (asObject X ≅ asObject Y) ↔ Isomorphic X Y := by
  constructor
  · rintro ⟨i⟩
    exact ⟨Discrete.eq_of_hom i.hom.1, ⟨i.hom.2⟩⟩
  · rintro ⟨h, ⟨e⟩⟩
    exact ⟨(eqToIso (congrArg Discrete.mk h)).prod (asIso (show X.2 ⟶ Y.2 from e))⟩

/-- The explicit quotient counts precisely the objects in the categorical skeleton. -/
def stackSkeletonEquiv : StackClasses ≃ Skeleton Fibre := by
  refine Equiv.ofBijective (Quotient.lift (fun X ↦ toSkeleton (asObject X))
    (fun X Y h ↦ toSkeleton_eq_toSkeleton_iff.mpr ((fibre_iso_iff X Y).mpr h))) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun X Y h ↦ (stackClass_iff X Y).mpr
      ((fibre_iso_iff X Y).mp (toSkeleton_eq_toSkeleton_iff.mp h))
  · intro y
    let Z := (fromSkeleton Fibre).obj y
    exact ⟨stackClass (Z.1.as, Z.2), toSkeleton_fromSkeleton_obj y⟩

/-- The original finite list parametrizes the skeleton, with nontrivial automorphisms. -/
theorem twelve_skeleton :
    Nat.card (Skeleton Fibre) = 12 ∧
    Function.Bijective (fun p : AffineEntry ↦ toSkeleton (asObject (entry p))) ∧
    ∀ F : Torsor, Nat.card (F ⟶ F) = 2 :=
  ⟨(Nat.card_congr stackSkeletonEquiv.symm).trans twelve_stack.2.1,
    stackSkeletonEquiv.bijective.comp listedStack_bijective, two_automorphisms⟩

end Q478.Twelve.TwelveStack
