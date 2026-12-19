import SixModificationBridge
import WindowImmersion

/-! # The equivariant open of an isolated normalization chart

Pull back the quotient transport through the target square of the selected
part. Its scheme-theoretic invariance survives passage to the original atlas.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.PathGeneration
namespace Positive.Whole.Split52
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

/-- Use the cartesian target square to lift a universal arrow, then its
source equation to descend the endpoint. The base of the transport is `g`. -/
private theorem patch_operator {S H T O : Scheme.{0}} {D : Atlas S} {R : Atlas H}
    {k : R.R ⟶ D.R} {c : R.U ⟶ D.U}
    (hs : k ≫ D.s = R.s ≫ c) (ht : IsPullback k R.t D.t c)
    (v : T ⟶ R.U) (g : T ⟶ O) (q : T ⟶ D.U) (hv : v ≫ c = q)
    (h : HasAction R v g) :
    ∃ f : pullback D.t q ⟶ T,
      f ≫ q = pullback.fst D.t q ≫ D.s ∧ f ≫ g = pullback.snd D.t q ≫ g := by
  obtain ⟨w,hg,hw⟩ := h
  let r := pullback.fst D.t q
  let x := pullback.snd D.t q
  let l := ht.lift r (x ≫ v) (by rw [Category.assoc,hv]; exact pullback.condition)
  have lk : l ≫ k = r := ht.lift_fst ..
  have lt : l ≫ R.t = x ≫ v := ht.lift_snd ..
  let u := pullback.lift l x lt
  have hsrc : (u ≫ w) ≫ v = l ≫ R.s := by rw [Category.assoc,hw,pullback.lift_fst_assoc]
  refine ⟨u ≫ w,?_,?_⟩
  · calc (u ≫ w) ≫ q = (u ≫ w) ≫ v ≫ c := by rw [hv]
         _ = r ≫ D.s := by rw [← Category.assoc,hsrc,Category.assoc,← hs,← Category.assoc,lk]
  · rw [Category.assoc,hg,pullback.lift_snd_assoc]

/-- On a monic window of a relatively closed node the two coordinates
force the action laws and identify the action with the given operator. -/
private theorem patch_action {S H X T O : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
    {a : X ⟶ D.U} {π : X ⟶ H} [Mono (prod.lift π a)] (A : AtlasAction D a π)
    (i : T ⟶ X) [Mono i] {τ : T ⟶ H} (hi : i ≫ π = τ)
    (g : T ⟶ O) (p : O ⟶ H) (hp : g ≫ p = τ)
    (f : pullback D.t (i ≫ a) ⟶ T)
    (hf : f ≫ i ≫ a = pullback.fst D.t (i ≫ a) ≫ D.s)
    (hg : f ≫ g = pullback.snd D.t (i ≫ a) ≫ g) :
    ∃ E : AtlasAction D (i ≫ a) τ, E.Equivariant A i ∧
      ∀ {Y : Scheme.{0}} {r : Y ⟶ D.R} {x y : Y ⟶ T},
        Carries E.act r x y → y ≫ g = x ≫ g := by
  subst τ
  have hπ : f ≫ i ≫ π = pullback.snd D.t (i ≫ a) ≫ i ≫ π := by
    rw [← hp,← Category.assoc,hg,Category.assoc]
  have sep {Y : Scheme.{0}} (x y : Y ⟶ T) (ha : x ≫ i ≫ a = y ≫ i ≫ a)
      (hb : x ≫ i ≫ π = y ≫ i ≫ π) : x = y := by
    apply (cancel_mono i).mp
    apply (cancel_mono (prod.lift π a)).mp
    apply prod.hom_ext <;> simp only [Category.assoc,prod.lift_fst,prod.lift_snd,ha,hb]
  obtain ⟨E⟩ := atlasAction_of_saturated D (i ≫ a) (i ≫ π) sep
    ((nodeSaturated_iff D _ _).mpr ⟨f,hπ,hf⟩)
  have he : E.act = f := sep _ _ (E.source.trans hf.symm) (E.over.trans hπ.symm)
  refine ⟨E,A.equivariant_of_mono i E,?_⟩
  rintro Y r x _ ⟨e,rfl⟩
  rw [he,Category.assoc,hg,pullback.lift_snd_assoc]

attribute [local instance] NormalModification.qc FinitePatch.inc

/-- The actual finite patch maps equivariantly into the smooth locus of
the node, with invariant quotient map on arbitrary scheme-valued tests. -/
theorem isolatedChart_action {S X : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
    {π : X ⟶ Sp ℂ} [IsAffine X] [LocallyOfFiniteType π] {a : X ⟶ D.U}
    {A : AtlasAction D a π} (N : NormalModification A) {b : Sp ℂ ⟶ S}
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} (P : RelativeScalarAtlas D b J)
    (B : N.IsolatedChart e P) (hN : N.O = π.smoothLocus) :
    let i := B.Q.v.hom ≫ B.C.e.hom ≫ N.O.ι.fromNormalization
    ∃ E : AtlasAction D (i ≫ a) B.Q.T.π, E.Equivariant A i ∧ IsOpenImmersion i ∧
      i ≫ π = B.Q.T.π ∧ Set.range i ⊆ (π.smoothLocus : Set X) ∧
      (∀ {Y : Scheme.{0}} {r : Y ⟶ D.R} {x y : Y ⟶ B.Q.T.X},
        Carries E.act r x y → y ≫ B.Q.g.hom = x ≫ B.Q.g.hom) := by
  intro i
  have hsub : Set.range i ⊆ (N.O : Set X) := by
    rintro _ ⟨x,rfl⟩
    exact B.inside (Set.mem_range_self x)
  have hi : IsOpenImmersion i := by
    unfold i
    rw [← Category.assoc]
    apply window_open_of_normalization
    rw [Category.assoc,N.O.range_ι]
    exact hsub
  have hπ : i ≫ π = B.Q.T.π := by
    have he : B.C.e.hom ≫ N.O.ι.fromNormalization ≫ π = B.C.complex.base := B.C.e.over
    unfold i
    rw [Category.assoc,Category.assoc,he]
    exact B.Q.v.over
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨hs,ht⟩ := N.part_cartesian e B.C
  obtain ⟨f,hf,hg⟩ := patch_operator hs.w ht B.Q.v.hom B.Q.g.hom (i ≫ a)
    (by simp only [i,Category.assoc]) B.Q.orbit.action
  obtain ⟨E,eqv,inv⟩ := patch_action A i hπ B.Q.g.hom B.Q.O.π B.Q.g.over f hf hg
  exact ⟨E,eqv,hi,hπ,by rw [← hN]; exact hsub,inv⟩

#print axioms isolatedChart_action
end Positive.Whole.Split52
end
