import TestStrict46Frame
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

/-- An onto family of lifts to the modification is automatically dominant
on the indicated étale chart. Only the isomorphism locus is used here. -/
theorem dom_lift {W T : Scheme.{0}} {m : W ⟶ B.U} [Etale m]
    {d : T ⟶ W} [Surjective d] {k : T ⟶ A.N.Y} (h : d ≫ m = k ≫ A.q) :
    IsDominant (pullback.lift d k h) := by
  let z := pullback.snd m A.q
  let j := pullback.fst z A.N.j
  have : IsDominant A.N.j := ⟨A.N.dense⟩
  have : IsDominant j := isDominant_fst_of_isPullback_open (IsPullback.of_hasPullback z A.N.j) z.isOpenMap
  let f := pullback.fst m A.q
  let b := pullback.fst (j ≫ f) d
  let c := pullback.snd (j ≫ f) d
  have w : (b ≫ j) ≫ f = c ≫ d := by rw [Category.assoc]; exact pullback.condition
  have u : (b ≫ j) ≫ z = c ≫ k := by
    have u₁ : ((b ≫ j) ≫ z) ≫ A.q = (b ≫ pullback.snd z A.N.j) ≫ A.U.ι := by
      rw [Category.assoc b j,show j ≫ z = _ from pullback.condition,Category.assoc,
        Category.assoc _ A.N.j,A.resolves.comm,Category.assoc]
    apply unique_over_open A.resolves.isPullback u₁
    rw [← u₁,Category.assoc c,h.symm,← Category.assoc c d,← w,Category.assoc (b ≫ j),
      show f ≫ m = z ≫ A.q from pullback.condition,Category.assoc (b ≫ j)]
  have eq : c ≫ pullback.lift d k h = b ≫ j := by
    apply pullback.hom_ext
    · rw [Category.assoc c,pullback.lift_fst]; exact w.symm
    · rw [Category.assoc c,pullback.lift_snd]; exact u.symm
  have : IsDominant (c ≫ pullback.lift d k h) := by rw [eq]; infer_instance
  exact IsDominant.of_comp c _

abbrev pairEnd (I : ComplexAtlas B) := (twoLeg I).hom ≫ B.t

theorem pair_etale : Etale (pairEnd I) := by
  have : Etale (twoLeg I).hom := MorphismProperty.of_isPullback (P := @Etale)
    (SFT.pullback_hom I.tgt I.src) B.targetEtale
  unfold pairEnd; infer_instance

theorem pair_lift (Q : PairResolution E) : Q.p.hom ≫ pairEnd I = (Q.b.hom ≫ E.v) ≫ A.q := by
  have w : Q.b.hom ≫ E.d = Q.p.hom ≫ (twoLeg I).hom := congrArg SFT.Hom.hom Q.snd
  rw [Category.assoc Q.b.hom,E.right,← Category.assoc Q.b.hom,w,Category.assoc]

theorem pair_dom (Q : PairResolution E) : IsDominant (pullback.lift _ _ (pair_lift E Q)) := by
  have := Q.onto
  have := pair_etale (I := I)
  exact dom_lift (A := A) (pair_lift E Q)

theorem unit_dom : IsDominant ((unitArrow E).hom ≫ E.v) := by
  let d := (pullback.snd (forget E) I.unit).hom
  have : Surjective d := MorphismProperty.of_isPullback (P := @Surjective)
    (SFT.pullback_hom (forget E) I.unit) E.onto
  have w : (unitArrow E).hom ≫ E.d = d ≫ B.unit := (SFT.pullback_hom (forget E) I.unit).w
  have h : d ≫ 𝟙 B.U = ((unitArrow E).hom ≫ E.v) ≫ A.q := by
    rw [Category.assoc (unitArrow E).hom,E.right,← Category.assoc (unitArrow E).hom,w,
      Category.assoc,B.unit_t]
  have := dom_lift (A := A) h
  have hv : pullback.lift _ _ h ≫ pullback.snd (𝟙 B.U) A.q = (unitArrow E).hom ≫ E.v :=
    pullback.lift_snd ..
  rw [← hv]; infer_instance

section Eval
variable {X T W : Scheme.{0}} {a : X ⟶ B.U} (u : pullback B.t a ⟶ X)
  (su : u ≫ a = pullback.fst B.t a ≫ B.s)

abbrev eval (r : T ⟶ B.R) (x : T ⟶ X) (h : r ≫ B.t = x ≫ a) := pullback.lift r x h ≫ u

include su in
theorem eval_source (r : T ⟶ B.R) (x : T ⟶ X) (h : r ≫ B.t = x ≫ a) :
    eval u r x h ≫ a = r ≫ B.s := by rw [eval,Category.assoc,su,pullback.lift_fst_assoc]

theorem pre_eval (i : W ⟶ T) (r : T ⟶ B.R) (x : T ⟶ X) (h : r ≫ B.t = x ≫ a) :
    i ≫ eval u r x h = eval u (i ≫ r) (i ≫ x) (by rw [Category.assoc,h,Category.assoc]) := by
  rw [eval,← Category.assoc,eval]; congr 1; apply pullback.hom_ext <;> simp

abbrev chain (r s : T ⟶ B.R) (x : T ⟶ X) (h : r ≫ B.t = s ≫ B.s) (k : s ≫ B.t = x ≫ a) :
    T ⟶ X := eval u r (eval u s x k) (h.trans (eval_source u su s x k).symm)

theorem pre_chain (i : W ⟶ T) (r s : T ⟶ B.R) (x : T ⟶ X)
    (h : r ≫ B.t = s ≫ B.s) (k : s ≫ B.t = x ≫ a) :
    i ≫ chain u su r s x h k = chain u su (i ≫ r) (i ≫ s) (i ≫ x)
      (by rw [Category.assoc,h,Category.assoc]) (by rw [Category.assoc,k,Category.assoc]) := by
  simp only [chain,pre_eval]
end Eval

section Criterion
variable {X T W : Scheme.{0}} {a : X ⟶ B.U} (u : pullback B.t a ⟶ X)
  (su : u ≫ a = pullback.fst B.t a ≫ B.s)

theorem legs (v : T ⟶ (pairScheme I).X) : (v ≫ (oneLeg I).hom) ≫ B.t = (v ≫ (twoLeg I).hom) ≫ B.s := by
  rw [Category.assoc,Category.assoc]
  exact congrArg (v ≫ ·) (SFT.pullback_hom I.tgt I.src).w

theorem product_leg (v : T ⟶ (pairScheme I).X) :
    v ≫ (mult I).hom = B.join (v ≫ (oneLeg I).hom) (v ≫ (twoLeg I).hom) (legs v) :=
  B.pre_join v (oneLeg I).hom (twoLeg I).hom (SFT.pullback_hom I.tgt I.src).w

def PairLaw (v : T ⟶ (pairScheme I).X) (x : T ⟶ X) (h : v ≫ pairEnd I = x ≫ a) : Prop :=
  chain u su (v ≫ (oneLeg I).hom) (v ≫ (twoLeg I).hom) x (legs v) ((Category.assoc ..).trans h) =
    eval u (v ≫ (mult I).hom) x (by rw [product_leg,B.join_t,Category.assoc]; exact h)

theorem PairLaw.pre {v : T ⟶ (pairScheme I).X} {x : T ⟶ X} {h : v ≫ pairEnd I = x ≫ a}
    (z : PairLaw u su v x h) (i : W ⟶ T) : PairLaw u su (i ≫ v) (i ≫ x)
      (by rw [Category.assoc,h,Category.assoc]) := by
  unfold PairLaw at z ⊢
  simpa only [pre_chain,pre_eval,Category.assoc i v] using congrArg (i ≫ ·) z

variable {π : X ⟶ Sp ℂ} (ou : u ≫ π = pullback.snd B.t a ≫ π)

include ou in
theorem eval_over (r : T ⟶ B.R) (x : T ⟶ X) (h : r ≫ B.t = x ≫ a) :
    eval u r x h ≫ π = x ≫ π := by rw [eval,Category.assoc,ou,pullback.lift_snd_assoc]

include ou in
/-- Two identities on dominant tests suffice. The resulting action works
on arbitrary schemes, not just reduced complex points. -/
theorem action [Smooth π] [IsSeparated π]
    (j : W ⟶ X) [IsDominant j]
    (hj : eval u (j ≫ a ≫ B.unit) j (by simp) = j)
    (v : T ⟶ (pairScheme I).X) (x : T ⟶ X) (h : v ≫ pairEnd I = x ≫ a)
    [IsDominant (pullback.lift v x h)] (z : PairLaw u su v x h) :
    ∃ C : AtlasAction B a π, C.act = u := by
  have := Smooth.isReduced π
  have hu : eval u (a ≫ B.unit) (𝟙 X) (by simp) = 𝟙 X := by
    apply ext_of_isDominant_of_isSeparated π (eval_over u ou ..) j
    simpa only [pre_eval,Category.comp_id] using hj
  let F := pullback.fst (pairEnd I) a
  let G := pullback.snd (pairEnd I) a
  have hp : PairLaw u su F G pullback.condition := by
    have := pair_etale (I := I)
    have : AlgebraicGeometry.IsReduced (pullback (pairEnd I) a) := Smooth.isReduced G
    unfold PairLaw
    apply ext_of_isDominant_of_isSeparated π _ (pullback.lift v x h)
    · unfold PairLaw at z
      simpa only [pre_chain,pre_eval,← Category.assoc (pullback.lift v x h) F,
        show pullback.lift v x h ≫ F = v from pullback.lift_fst ..,
        show pullback.lift v x h ≫ G = x from pullback.lift_snd ..] using z
    · rw [chain,eval_over u ou,eval_over u ou,eval_over u ou]
  refine ⟨⟨u,su,ou,?_,?_⟩,rfl⟩
  · intro P y
    refine ⟨by simp,?_⟩
    simpa only [pre_eval,Category.comp_id,eval] using congrArg (y ≫ ·) hu
  · intro P r s x y w e k l
    obtain ⟨es,rfl⟩ := k
    obtain ⟨er,rfl⟩ := l
    let d := (SFT.pullback_hom I.tgt I.src).lift r s e
    have dr : d ≫ (oneLeg I).hom = r := IsPullback.lift_fst ..
    have ds : d ≫ (twoLeg I).hom = s := IsPullback.lift_snd ..
    have dc : d ≫ (mult I).hom = B.join r s e := by simp only [product_leg,dr,ds]
    have hh : d ≫ pairEnd I = x ≫ a := by rw [pairEnd,← Category.assoc,ds,es]
    have hh' := PairLaw.pre u su hp (pullback.lift d x hh)
    have hz : PairLaw u su d x hh := by
      simpa only [F,G,pullback.lift_fst,pullback.lift_snd] using hh'
    unfold PairLaw at hz
    refine ⟨(B.join_t ..).trans es,?_⟩
    simpa only [dr,ds,dc,chain,eval] using hz.symm
end Criterion
end Positive.TheoremSix.Isolated.Strict46
