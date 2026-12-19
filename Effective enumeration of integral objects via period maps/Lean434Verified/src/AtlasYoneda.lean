import AtlasComparison
import CoverFamilies

/-!
# Recovering the atlas operations from a universal isomorphism

For an object `A` on `U`, a single isomorphism on `R` induces the evaluation on
all test schemes by pseudofunctorial pullback. We assume its universal property
on isomorphisms with prescribed endpoints. In particular we do not supply a
coding function, a naturality condition on it, or pointwise composition laws.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite Bicategory Bridge434.Cech
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Positive.Output.AtlasComparison

namespace Positive.Output.AtlasYoneda
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {S : Scheme.{0}}

/-- Geometric data of the two projections, before specifying any operations. -/
structure Diagram (S : Scheme.{0}) where
  U : Scheme.{0}
  R : Scheme.{0}
  p : U ⟶ S
  s : R ⟶ U
  t : R ⟶ U
  base_eq : s ≫ p = t ≫ p
  finite : IsFinite (pullback.lift s t base_eq)
  sourceEtale : Etale s
  targetEtale : Etale t

/-- Forget the operations in the input equations. -/
def diagram (D : Atlas S) : Diagram S :=
  ⟨D.U, D.R, D.p, D.s, D.t, D.over, D.finite, D.sourceEtale, D.targetEtale⟩

namespace Diagram
variable (G : Diagram S)

abbrev chart := Over.mk G.p
abbrev arrows := dom G.chart G.s
abbrev src : G.arrows ⟶ G.chart := leg G.chart G.s
abbrev tgt : G.arrows ⟶ G.chart := Over.homMk G.t G.base_eq.symm

abbrev Fibre {W : Over S} (x y : W ⟶ G.chart) :=
  {r : W.left ⟶ G.R // r ≫ G.s = x.left ∧ r ≫ G.t = y.left}

variable {G} {W Z : Over S} {x y : W ⟶ G.chart}

def base (r : G.Fibre x y) : W ⟶ G.arrows := liftLeg x r.val r.property.1

theorem base_src (r : G.Fibre x y) : base r ≫ G.src = x :=
  Over.OverMorphism.ext r.property.1

theorem base_tgt (r : G.Fibre x y) : base r ≫ G.tgt = y :=
  Over.OverMorphism.ext r.property.2

def pre (r : G.Fibre x y) (j : Z ⟶ W) (x' y' : Z ⟶ G.chart)
    (hx : j ≫ x = x') (hy : j ≫ y = y') : G.Fibre x' y' := by
  refine ⟨j.left ≫ r.val, ?_, ?_⟩
  · rw [Category.assoc, r.property.1]; exact congrArg (·.left) hx
  · rw [Category.assoc, r.property.2]; exact congrArg (·.left) hy

variable (G)
/-- The universal composable pair of arrows. -/
abbrev pairs := dom G.arrows (pullback.fst G.t G.s)
abbrev first : G.pairs ⟶ G.arrows := leg G.arrows (pullback.fst G.t G.s)
abbrev second : G.pairs ⟶ G.arrows :=
  liftLeg (G.first ≫ G.tgt) (pullback.snd G.t G.s) pullback.condition.symm
abbrev start := G.first ≫ G.src
abbrev middle := G.first ≫ G.tgt
abbrev finish := G.second ≫ G.tgt

def lhs : G.Fibre G.start G.middle := ⟨pullback.fst G.t G.s, rfl, rfl⟩
def rhs : G.Fibre G.middle G.finish := ⟨pullback.snd G.t G.s, pullback.condition.symm, rfl⟩

end Diagram

variable {F : Target S} {G : Diagram S} {W Z : Over S}

/-- Evaluation is fixed by the section over the arrow scheme. -/
def evaluate {A : Value F G.chart}
    (e : (res F G.src).obj A ≅ (res F G.tgt).obj A)
    {W : Over S} (x y : W ⟶ G.chart) (r : G.Fibre x y) :
    (res F x).obj A ≅ (res F y).obj A :=
  pullIso e (Diagram.base r) x y (Diagram.base_src r) (Diagram.base_tgt r)

/-- `R` represents the isomorphisms between the two pullbacks of the family on `U`.
The bijectivity assertion concerns the prescribed map `evaluate`, not an arbitrary
choice of fibrewise bijections. -/
structure Representation (F : Target S) (G : Diagram S) where
  A : Value F G.chart
  univ : (res F G.src).obj A ≅ (res F G.tgt).obj A
  bijective {W : Over S} (x y : W ⟶ G.chart) : Function.Bijective (evaluate univ x y)

namespace Representation
variable (P : Representation F G)

/-- Local surjectivity on the objects of the target. -/
def Covers : Prop := ∀ {T : Over S} (X : Value F T),
  ∃ (V : Over S) (p : V ⟶ T) (_ : Etale p.left) (_ : Surjective p.left)
    (x : V ⟶ G.chart), Nonempty ((res F x).obj P.A ≅ (res F p).obj X)

/-- The inverse to evaluation is determined by the universal property. -/
def classify (x y : W ⟶ G.chart) :
    ((res F x).obj P.A ≅ (res F y).obj P.A) ≃ G.Fibre x y :=
  (Equiv.ofBijective _ (P.bijective x y)).symm

@[simp] theorem classify_evaluate (x y : W ⟶ G.chart) (r : G.Fibre x y) :
    P.classify x y (evaluate P.univ x y r) = r :=
  (P.classify x y).apply_symm_apply r

@[simp] theorem evaluate_classify (x y : W ⟶ G.chart)
    (a : (res F x).obj P.A ≅ (res F y).obj P.A) :
    evaluate P.univ x y (P.classify x y a) = a :=
  (P.classify x y).symm_apply_apply a

theorem evaluate_pre (x y : W ⟶ G.chart) (r : G.Fibre x y)
    (j : Z ⟶ W) (x' y' : Z ⟶ G.chart) (hx : j ≫ x = x') (hy : j ≫ y = y') :
    evaluate P.univ x' y' (Diagram.pre r j x' y' hx hy) =
      pullIso (evaluate P.univ x y r) j x' y' hx hy := by
  apply Iso.ext
  simp only [evaluate, pullIso, pullHom_pullHom]
  rfl

/-- Naturality of the classifying map follows from the pseudofunctor compositors. -/
theorem classify_pre (x y : W ⟶ G.chart) (a : (res F x).obj P.A ≅ (res F y).obj P.A)
    (j : Z ⟶ W) (x' y' : Z ⟶ G.chart) (hx : j ≫ x = x') (hy : j ≫ y = y') :
    (P.classify x' y' (pullIso a j x' y' hx hy)).val = j.left ≫ (P.classify x y a).val := by
  have h := P.evaluate_pre x y (P.classify x y a) j x' y' hx hy
  rw [P.evaluate_classify] at h
  rw [← h, P.classify_evaluate]
  rfl

/-- Classify the identity over the chart, the inverse over `R`, and the composite
on the single test object `R ×[U] R`. -/
def unit : G.U ⟶ G.R := (P.classify (𝟙 G.chart) (𝟙 G.chart) (.refl _)).val
def inversion : G.R ⟶ G.R := (P.classify G.tgt G.src P.univ.symm).val
def composite := evaluate P.univ G.start G.middle G.lhs ≪≫ evaluate P.univ G.middle G.finish G.rhs
def mul : pullback G.t G.s ⟶ G.R := (P.classify G.start G.finish P.composite).val

/-- The represented geometric atlas. -/
def atlas : Atlas S :=
  ⟨G.U, G.R, G.p, G.s, G.t, G.base_eq, G.finite, G.sourceEtale, G.targetEtale,
    P.unit, P.inversion,
    (P.classify (𝟙 G.chart) (𝟙 G.chart) (.refl _)).property.1,
    (P.classify (𝟙 G.chart) (𝟙 G.chart) (.refl _)).property.2,
    (P.classify G.tgt G.src P.univ.symm).property.1,
    (P.classify G.tgt G.src P.univ.symm).property.2,
    P.mul, (P.classify G.start G.finish P.composite).property.1,
    (P.classify G.start G.finish P.composite).property.2⟩

theorem classify_id (x : W ⟶ G.chart) :
    (P.classify x x (.refl _)).val = x.left ≫ P.unit := by
  have h := P.classify_pre (𝟙 G.chart) (𝟙 G.chart) (.refl _) x x x
    (Category.comp_id _) (Category.comp_id _)
  have e : pullIso (F := F) (x := 𝟙 G.chart) (y := 𝟙 G.chart) (M₁ := P.A) (M₂ := P.A)
      (.refl _) x x x (Category.comp_id _) (Category.comp_id _) = .refl _ := by
    apply Iso.ext
    simp [pullIso, pullHom, res]
  rw [e] at h
  exact h

theorem classify_inv (x y : W ⟶ G.chart) (r : G.Fibre x y) :
    (P.classify y x (evaluate P.univ x y r).symm).val = r.val ≫ P.inversion :=
  P.classify_pre G.tgt G.src P.univ.symm (Diagram.base r) y x
    (Diagram.base_tgt r) (Diagram.base_src r)

/-- The universal multiplication acts as composition on every isomorphism fibre. -/
theorem classify_mul (x y z : W ⟶ G.chart) (r : G.Fibre x y) (s : G.Fibre y z) :
    (P.classify x z (evaluate P.univ x y r ≪≫ evaluate P.univ y z s)).val =
      P.atlas.join r.val s.val (r.property.2.trans s.property.1.symm) := by
  let f := pullback.lift r.val s.val (r.property.2.trans s.property.1.symm)
  let j : W ⟶ G.pairs := liftLeg (Diagram.base r) f (pullback.lift_fst ..)
  have hj : j ≫ G.first = Diagram.base r := Over.OverMorphism.ext (pullback.lift_fst ..)
  have hk : j ≫ G.second = Diagram.base s := Over.OverMorphism.ext (pullback.lift_snd ..)
  have hx : j ≫ G.start = x := by rw [Diagram.start, ← Category.assoc, hj, Diagram.base_src]
  have hy : j ≫ G.middle = y := by rw [Diagram.middle, ← Category.assoc, hj, Diagram.base_tgt]
  have hz : j ≫ G.finish = z := by rw [Diagram.finish, ← Category.assoc, hk, Diagram.base_tgt]
  have h₁ := P.evaluate_pre G.start G.middle G.lhs j x y hx hy
  have h₂ := P.evaluate_pre G.middle G.finish G.rhs j y z hy hz
  rw [show Diagram.pre G.lhs j x y hx hy = r from Subtype.ext (pullback.lift_fst ..)] at h₁
  rw [show Diagram.pre G.rhs j y z hy hz = s from Subtype.ext (pullback.lift_snd ..)] at h₂
  have e : pullIso P.composite j x z hx hz =
      (evaluate P.univ x y r ≪≫ evaluate P.univ y z s) := by
    rw [h₁, h₂]
    apply Iso.ext
    exact pull_comp _ _ j x y z hx hy hz
  rw [← e, P.classify_pre]
  rfl

theorem classify_comp (x y z : W ⟶ G.chart)
    (a : (res F x).obj P.A ≅ (res F y).obj P.A) (b : (res F y).obj P.A ≅ (res F z).obj P.A) :
    (P.classify x z (a ≪≫ b)).val =
      P.atlas.join (P.classify x y a).val (P.classify y z b).val
        ((P.classify x y a).property.2.trans (P.classify y z b).property.1.symm) := by
  have h := P.classify_mul x y z (P.classify x y a) (P.classify y z b)
  rw [P.evaluate_classify, P.evaluate_classify] at h
  exact h

private theorem join_eq {x y z : W ⟶ G.chart} {r s : W.left ⟶ G.R}
    {a : (res F x).obj P.A ≅ (res F y).obj P.A} {b : (res F y).obj P.A ≅ (res F z).obj P.A}
    (ha : (P.classify x y a).val = r) (hb : (P.classify y z b).val = s)
    (h : r ≫ G.t = s ≫ G.s) : (P.classify x z (a ≪≫ b)).val = P.atlas.join r s h := by
  subst r s
  exact P.classify_comp x y z a b

section Laws
variable {B : Scheme.{0}}

private theorem unary (r : B ⟶ G.R) :
    P.atlas.join (r ≫ P.atlas.s ≫ P.atlas.unit) r (by simp) = r ∧
    P.atlas.join r (r ≫ P.atlas.t ≫ P.atlas.unit) (by simp) = r ∧
    P.atlas.join r (r ≫ P.atlas.inv) (by simp) = r ≫ P.atlas.s ≫ P.atlas.unit ∧
    P.atlas.join (r ≫ P.atlas.inv) r (by simp) = r ≫ P.atlas.t ≫ P.atlas.unit := by
  let j := leg G.arrows r
  let x := j ≫ G.src
  let y := j ≫ G.tgt
  let f : G.Fibre x y := ⟨r, rfl, rfl⟩
  let a := evaluate P.univ x y f
  have ha : (P.classify x y a).val = r := congrArg Subtype.val (P.classify_evaluate x y f)
  have hi : (P.classify y x a.symm).val = r ≫ P.atlas.inv := P.classify_inv x y f
  have hx : (P.classify x x (.refl _)).val = r ≫ P.atlas.s ≫ P.atlas.unit :=
    (P.classify_id x).trans (Category.assoc ..)
  have hy : (P.classify y y (.refl _)).val = r ≫ P.atlas.t ≫ P.atlas.unit :=
    (P.classify_id y).trans (Category.assoc ..)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← P.join_eq hx ha, Iso.refl_trans, ha]
  · rw [← P.join_eq ha hy, Iso.trans_refl, ha]
  · rw [← P.join_eq ha hi, Iso.self_symm_id, hx]
  · rw [← P.join_eq hi ha, Iso.symm_self_id, hy]

private theorem associative (r s t : B ⟶ G.R) (h : r ≫ G.t = s ≫ G.s) (k : s ≫ G.t = t ≫ G.s) :
    P.atlas.join (P.atlas.join r s h) t (by rw [Atlas.join_t]; exact k) =
    P.atlas.join r (P.atlas.join s t k) (by rw [Atlas.join_s]; exact h) := by
  let j := leg G.arrows r
  let x := j ≫ G.src
  let y := j ≫ G.tgt
  let l := liftLeg y s h.symm
  let z := l ≫ G.tgt
  let m := liftLeg z t k.symm
  let w := m ≫ G.tgt
  let f : G.Fibre x y := ⟨r, rfl, rfl⟩
  let g : G.Fibre y z := ⟨s, h.symm, rfl⟩
  let i : G.Fibre z w := ⟨t, k.symm, rfl⟩
  have ha : (P.classify x y (evaluate P.univ x y f)).val = r :=
    congrArg Subtype.val (P.classify_evaluate x y f)
  have hb : (P.classify y z (evaluate P.univ y z g)).val = s :=
    congrArg Subtype.val (P.classify_evaluate y z g)
  have hc : (P.classify z w (evaluate P.univ z w i)).val = t :=
    congrArg Subtype.val (P.classify_evaluate z w i)
  rw [← P.join_eq (P.join_eq ha hb h) hc, ← P.join_eq ha (P.join_eq hb hc k), Iso.trans_assoc]

/-- All groupoid laws are consequences of representation. -/
instance groupoidLaws : GroupoidLaws P.atlas where
  left r := (P.unary r).1
  right r := (P.unary r).2.1
  inverse r := (P.unary r).2.2.1
  inverse' r := (P.unary r).2.2.2
  assoc := P.associative

end Laws

section Groupoidal
variable [∀ W : Over S, IsGroupoid (Value F W)]

/-- In a stack in groupoids the isomorphism fibre also represents all arrows. -/
def code (x y : W ⟶ G.chart) :
    ((res F x).obj P.A ⟶ (res F y).obj P.A) ≃ G.Fibre x y where
  toFun f := P.classify x y (asIso f)
  invFun r := (evaluate P.univ x y r).hom
  left_inv f := by
    dsimp only
    rw [P.evaluate_classify, asIso_hom]
  right_inv r := by
    dsimp only
    rw [show asIso (evaluate P.univ x y r).hom = evaluate P.univ x y r from Iso.ext rfl,
      P.classify_evaluate]

theorem code_id (x : W ⟶ G.chart) : (P.code x x (𝟙 _)).val = x.left ≫ P.unit := by
  change (P.classify x x (asIso (𝟙 _))).val = _
  rw [show asIso (𝟙 ((res F x).obj P.A)) = Iso.refl _ from Iso.ext rfl]
  exact P.classify_id x

theorem code_comp (x y z : W ⟶ G.chart)
    (a : (res F x).obj P.A ⟶ (res F y).obj P.A) (b : (res F y).obj P.A ⟶ (res F z).obj P.A) :
    (P.code x z (a ≫ b)).val = P.atlas.join (P.code x y a).val (P.code y z b).val
      ((P.code x y a).property.2.trans (P.code y z b).property.1.symm) := by
  change (P.classify x z (asIso (a ≫ b))).val = _
  rw [show asIso (a ≫ b) = asIso a ≪≫ asIso b from Iso.ext rfl]
  exact P.classify_comp x y z (asIso a) (asIso b)

theorem code_pre (x y : W ⟶ G.chart) (a : (res F x).obj P.A ⟶ (res F y).obj P.A)
    (j : Z ⟶ W) (x' y' : Z ⟶ G.chart) (hx : j ≫ x = x') (hy : j ≫ y = y') :
    (P.code x' y' (pullHom a j x' y' hx hy)).val = j.left ≫ (P.code x y a).val := by
  change (P.classify x' y' (asIso (pullHom a j x' y' hx hy))).val = _
  rw [show asIso (pullHom a j x' y' hx hy) = pullIso (asIso a) j x' y' hx hy from Iso.ext rfl]
  exact P.classify_pre x y (asIso a) j x' y' hx hy

/-- Entry point when only the two projections and the universal isomorphism are given. -/
def presentation (h : P.Covers) : Presentation F P.atlas where
  A := P.A
  code := P.code
  unit := P.code_id
  comp := P.code_comp
  pre := P.code_pre
  localLift := h

end Groupoidal

section Input
variable {D : Atlas S} (Q : Representation F (diagram D))

/-- The single cocycle equation for an atlas with a specified multiplication.
It is tested over `R ×[U] R` itself. -/
def Cocycle : Prop :=
  evaluate Q.univ (diagram D).start (diagram D).finish ⟨D.mul, D.mul_s, D.mul_t⟩ = Q.composite

theorem cocycle_iff : Q.Cocycle ↔ Q.mul = D.mul := by
  let x := (diagram D).start
  let z := (diagram D).finish
  let m : (diagram D).Fibre x z := ⟨D.mul, D.mul_s, D.mul_t⟩
  change evaluate Q.univ x z m = Q.composite ↔ (Q.classify x z Q.composite).val = m.val
  constructor
  · intro h
    rw [← h, Q.classify_evaluate]
  · intro h
    rw [← show Q.classify x z Q.composite = m from Subtype.ext h, Q.evaluate_classify]

theorem join_input (h : Q.Cocycle) {B : Scheme.{0}} (r s : B ⟶ D.R)
    (e : r ≫ D.t = s ≫ D.s) : Q.atlas.join r s e = D.join r s e :=
  congrArg (pullback.lift r s e ≫ ·) (Q.cocycle_iff.mp h)

variable [GroupoidLaws D]

/-- The two units coincide by the mixed left and right unit equations. -/
theorem unit_eq (h : Q.Cocycle) : Q.unit = D.unit := by
  have hs : Q.unit ≫ D.s = 𝟙 _ := Q.atlas.unit_s
  have ht : D.unit ≫ Q.atlas.t = 𝟙 _ := D.unit_t
  refine (GroupoidLaws.left (D := D) Q.unit).symm.trans ?_
  refine Eq.trans ?_ (GroupoidLaws.right (D := Q.atlas) D.unit)
  refine Eq.trans ?_ (Q.join_input h D.unit (D.unit ≫ Q.atlas.t ≫ Q.atlas.unit) (by
    change _ = (D.unit ≫ Q.atlas.t ≫ Q.atlas.unit) ≫ Q.atlas.s
    rw [Category.assoc, Category.assoc, Q.atlas.unit_s, Category.comp_id]; rfl)).symm
  apply Datum.join_congr (D := D)
  · rw [← Category.assoc, hs, Category.id_comp]
  · rw [← Category.assoc, ht, Category.id_comp]; rfl

private theorem inverse_unique {B : Scheme.{0}} (r s : B ⟶ D.R) (e : r ≫ D.t = s ≫ D.s)
    (h : D.join r s e = r ≫ D.s ≫ D.unit) : s = r ≫ D.inv := by
  refine (GroupoidLaws.left (D := D) s).symm.trans ?_
  refine Eq.trans ?_ ((GroupoidLaws.assoc (D := D) (r ≫ D.inv) r s (by simp) e).trans ?_)
  · apply Datum.join_congr (D := D) _ rfl
    rw [GroupoidLaws.inverse', ← Category.assoc, ← e, Category.assoc]
  · refine Eq.trans ?_ (GroupoidLaws.right (D := D) (r ≫ D.inv))
    apply Datum.join_congr (D := D) rfl
    rw [h, Category.assoc, D.inv_t_assoc]

/-- The inverse in the equations is forced by the same cocycle, without a
separate compatibility test on the inverse map. -/
theorem inversion_eq (h : Q.Cocycle) : Q.inversion = D.inv := by
  have hs : Q.inversion ≫ D.s = D.t := Q.atlas.inv_s
  have hi : D.join (𝟙 D.R) Q.inversion (by rw [hs, Category.id_comp]) =
      𝟙 D.R ≫ D.s ≫ D.unit := by
    refine (Q.join_input h _ _ _).symm.trans ?_
    refine Eq.trans ?_ ((GroupoidLaws.inverse (D := Q.atlas) (𝟙 D.R)).trans ?_)
    · exact Datum.join_congr (D := Q.atlas) rfl (Category.id_comp Q.inversion).symm
    · exact congrArg (fun u ↦ 𝟙 D.R ≫ D.s ≫ u) (Q.unit_eq h)
  exact (inverse_unique (D := D) _ _ _ hi).trans (Category.id_comp _)

/-- The original atlas, including all operations, is recovered exactly. -/
theorem atlas_eq (h : Q.Cocycle) : Q.atlas = D := by
  have hu := Q.unit_eq h
  have hi := Q.inversion_eq h
  have hm := Q.cocycle_iff.mp h
  cases D
  unfold atlas
  congr 1

/-- Use the original equations without changing the atlas used by enumeration. -/
def presentationFor [∀ W : Over S, IsGroupoid (Value F W)] (h : Q.Cocycle) (hc : Q.Covers) :
    Presentation F D where
  A := Q.A
  code := Q.code
  unit x := (Q.code_id x).trans (congrArg (x.left ≫ ·) (Q.unit_eq h))
  comp x y z a b := (Q.code_comp x y z a b).trans (Q.join_input h _ _ _)
  pre := Q.code_pre
  localLift := hc

end Input
end Representation

/-! ## Assembling local lifts on the disjoint union of pointed neighbourhoods -/

namespace Neighbourhoods
variable {I : Type} (Y : I → Over S)

abbrev total : Over S := Over.mk (Sigma.desc (fun i ↦ (Y i).hom))
abbrev inc (i : I) : Y i ⟶ total Y :=
  Over.homMk (Sigma.ι (fun j ↦ (Y j).left) i) (Sigma.ι_comp_desc _ _)

def desc {T : Over S} (p : ∀ i, Y i ⟶ T) : total Y ⟶ T :=
  Over.homMk (Sigma.desc (fun i ↦ (p i).left)) (by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Over.w]
    exact (Sigma.ι_comp_desc (fun j ↦ (Y j).hom) i).symm)

theorem inc_desc {T : Over S} (p : ∀ i, Y i ⟶ T) (i : I) : inc Y i ≫ desc Y p = p i :=
  Over.OverMorphism.ext (Sigma.ι_comp_desc _ _)

def onPiece {T : Over S} (p : ∀ i, Y i ⟶ T) (i : I) (X : Value F T) :
    (res F (p i)).obj X ≅ (res F (inc Y i)).obj ((res F (desc Y p)).obj X) :=
  (Cat.Hom.toNatIso (F.mapComp' (desc Y p).op.toLoc (inc Y i).op.toLoc (p i).op.toLoc
    (by rw [← inc_desc Y p i]; rfl))).app X

variable [F.IsStack (Scheme.etaleTopology.over S)]

private theorem empty_ext (F : Target S) [F.IsStack (Scheme.etaleTopology.over S)]
    (T : Over S) (he : IsEmpty T.left) {X Z : Value F T} (a b : X ⟶ Z) : a = b := by
  let f := fun _ : Empty ↦ 𝟙 T
  have : (F.toDescentData f).IsEquivalence := by
    apply F.isEquivalence_toDescentData (J := Scheme.etaleTopology.over S)
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun t ↦ (he.false t).elim, fun i ↦ i.elim⟩
  apply (F.toDescentData f).map_injective
  exact Pseudofunctor.DescentData.hom_ext (fun i ↦ i.elim)

/-- Distinct summands meet only over the empty scheme. Descent along the empty
family gives the required compatibility there, including for an empty index type. -/
theorem glue {X Z : Value F (total Y)}
    (e : ∀ i, (res F (inc Y i)).obj X ≅ (res F (inc Y i)).obj Z) : Nonempty (X ≅ Z) := by
  have : (F.toDescentData (inc Y)).IsEquivalence := by
    apply F.isEquivalence_toDescentData (J := Scheme.etaleTopology.over S)
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun t ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk (fun i ↦ (Y i).left)).surjective t
      exact ⟨i, y, (sigmaMk_mk (fun j ↦ (Y j).left) i y).symm⟩
    · change Etale (Sigma.ι (fun j ↦ (Y j).left) i)
      infer_instance
  let R := F.toDescentData (inc Y)
  refine ⟨R.preimageIso (Pseudofunctor.DescentData.isoMk e ?_)⟩
  intro T q i j a b ha hb
  have h : a.left ≫ Sigma.ι (fun i ↦ (Y i).left) i = b.left ≫ Sigma.ι (fun i ↦ (Y i).left) j :=
    congrArg (·.left) (ha.trans hb.symm)
  by_cases hij : i = j
  · subst j
    have hab : a = b := Over.OverMorphism.ext ((cancel_mono _).mp h)
    subst b
    rw [(R.obj X).hom_self q a ha, (R.obj Z).hom_self q a ha, Category.id_comp, Category.comp_id]
  · exact empty_ext F T (isEmpty_of_commSq_sigmaι_of_ne ⟨h⟩ hij) _ _

end Neighbourhoods

namespace Representation
open Neighbourhoods
variable (P : Representation F G)

/-- Every point admits a lift after an étale neighbourhood. The neighbourhood
can vary with the point and need not cover the entire test scheme. -/
def Pointwise : Prop := ∀ {T : Over S} (X : Value F T) (t : T.left),
  ∃ (V : Over S) (p : V ⟶ T) (_ : Etale p.left) (_ : t ∈ Set.range p.left)
    (x : V ⟶ G.chart), Nonempty ((res F x).obj P.A ≅ (res F p).obj X)

variable [F.IsStack (Scheme.etaleTopology.over S)]

/-- The stack axiom glues the local identifications over the coproduct. -/
theorem covers_of_pointwise (h : P.Pointwise) : P.Covers := by
  intro T X
  choose Y p he ht x e using h X
  have hc := (CoverFamilies.sigma_iff (fun i ↦ (p i).left)).mpr ⟨he, fun t ↦ ⟨t, ht t⟩⟩
  refine ⟨Neighbourhoods.total Y, Neighbourhoods.desc Y p, hc.1, hc.2,
    Neighbourhoods.desc Y x, Neighbourhoods.glue Y ?_⟩
  intro i
  exact (onPiece Y x i P.A).symm ≪≫ (e i).some ≪≫ onPiece Y p i X

/-- Direct input for the comparison and enumeration theorems of the fixed groupoid. -/
def ofPointwise {D : Atlas S} [GroupoidLaws D] [∀ W : Over S, IsGroupoid (Value F W)]
    (Q : Representation F (diagram D)) (h : Q.Cocycle) (hc : Q.Pointwise) : Presentation F D :=
  Q.presentationFor h (Q.covers_of_pointwise hc)

end Representation

#print axioms Representation.classify_pre
#print axioms Representation.classify_mul
#print axioms Representation.groupoidLaws
#print axioms Representation.presentation
#print axioms Representation.cocycle_iff
#print axioms Representation.unit_eq
#print axioms Representation.inversion_eq
#print axioms Representation.atlas_eq
#print axioms Representation.presentationFor
#print axioms Neighbourhoods.glue
#print axioms Representation.covers_of_pointwise
#print axioms Representation.ofPointwise

end
end Positive.Output.AtlasYoneda
