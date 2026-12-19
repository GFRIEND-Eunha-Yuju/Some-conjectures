import TestComponent51Nodes
import WholeCoverSaturation
import WholeActionGroupoid

/-! # Pullback of a complex window by an equivariant dominant map

The source and the old window need not be integral. The fibred action is
constructed on all test schemes; equality of source anchors on points alone
would not suffice. Dominance is enough because each old sheet is étale. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive Positive.Active Positive.Whole
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component51
variable {S B X Y V : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}
    {c : Y ⟶ D.U} {ρ : Y ⟶ B} {A : AtlasAction D a π} {C : AtlasAction D c ρ}
    {f : Y ⟶ X} {q : V ⟶ X} {E : AtlasAction D (q ≫ a) (q ≫ π)}

theorem fibred_action (hf : C.Equivariant A f) (he : E.Equivariant A q) :
    ∃ G : AtlasAction D (pullback.fst f q ≫ c) (pullback.fst f q ≫ ρ),
      G.Equivariant C (pullback.fst f q) ∧ G.Equivariant E (pullback.snd f q) := by
  let u := pullback.fst f q
  let v := pullback.snd f q
  have sq : u ≫ f = v ≫ q := pullback.condition
  have h : u ≫ c = v ≫ q ≫ a := by rw [← hf.anchor,← Category.assoc,sq,Category.assoc]
  let r := pullback.fst D.t (u ≫ c)
  let x := pullback.snd D.t (u ≫ c)
  have t : r ≫ D.t = x ≫ u ≫ c := pullback.condition
  let y := pullback.lift r (x ≫ u) (by rw [Category.assoc,t]) ≫ C.act
  let z := pullback.lift r (x ≫ v) (by rw [Category.assoc,t]; exact congrArg (x ≫ ·) h) ≫ E.act
  have hy : Carries C.act r (x ≫ u) y := ⟨_,rfl⟩
  have hz : Carries E.act r (x ≫ v) z := ⟨_,rfl⟩
  have yz : y ≫ f = z ≫ q := by
    have l := hf hy
    rw [Category.assoc,sq,← Category.assoc] at l
    exact A.unique l (he hz)
  let m := pullback.lift y z yz
  have mu : m ≫ u = y := pullback.lift_fst ..
  have mv : m ≫ v = z := pullback.lift_snd ..
  have iff {T : Scheme.{0}} {s : T ⟶ D.R} {i j : T ⟶ pullback f q} :
      Carries m s i j ↔ Carries C.act s (i ≫ u) (j ≫ u) ∧ Carries E.act s (i ≫ v) (j ≫ v) := by
    have forward (e : s ≫ D.t = i ≫ u ≫ c) :
        Carries C.act s (i ≫ u) ((pullback.lift s i e ≫ m) ≫ u) ∧
        Carries E.act s (i ≫ v) ((pullback.lift s i e ≫ m) ≫ v) := by
      rw [Category.assoc _ m u,mu,Category.assoc _ m v,mv]
      exact ⟨by simpa only [r,x,pullback.lift_fst,pullback.lift_snd_assoc] using C.pre hy (pullback.lift s i e),
        by simpa only [r,x,pullback.lift_fst,pullback.lift_snd_assoc] using E.pre hz (pullback.lift s i e)⟩
    constructor
    · rintro ⟨e,rfl⟩; exact forward e
    · rintro ⟨k,l⟩
      have e : s ≫ D.t = i ≫ u ≫ c := by rw [← Category.assoc]; exact (C.ends k).1
      exact ⟨e,pullback.hom_ext (C.unique (forward e).1 k) (E.unique (forward e).2 l)⟩
  refine ⟨⟨m,?_,?_,?_,?_⟩,fun {_ _ _ _} k => (iff.mp k).1,fun {_ _ _ _} k => (iff.mp k).2⟩
  · rw [← Category.assoc,mu]; exact (C.ends hy).2.1
  · rw [← Category.assoc,mu,← Category.assoc x]; exact (C.ends hy).2.2
  · intro T i
    apply iff.mpr
    exact ⟨by simpa only [Category.assoc] using C.unit (i ≫ u),
      by change Carries _ (i ≫ (u ≫ c) ≫ D.unit) _ _; rw [h]; simpa only [Category.assoc] using E.unit (i ≫ v)⟩
  · intro T s s' i j k e l n
    exact iff.mpr ⟨C.cocycle e (iff.mp l).1 (iff.mp n).1,E.cocycle e (iff.mp l).2 (iff.mp n).2⟩

/-- The whole finite étale cover, not only the open carrying the map, is
pulled back. No geometric connectedness is necessary. -/
theorem pull_window {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ} {A : AtlasAction D a π}
    {C : AtlasAction D c ρ} {R : X.Opens} [IsDominant f]
    (hf : C.Equivariant A f) (hπ : f ≫ π = ρ) (hw : ComplexWindow A R) :
    ComplexWindow C (f ⁻¹ᵁ R) := by
  obtain ⟨L,k,_,_,_,H,hk,U,_,hs,hr,W,sm,pr,integ,dim,big,g,hg,hi,eg⟩ := hw
  let u := pullback.fst f k
  let v := pullback.snd f k
  have sq : u ≫ f = v ≫ k := pullback.condition
  obtain ⟨G,hu,hv⟩ := fibred_action hf hk
  have : IsDominant v := isDominant_fst_of_isPullback_open (IsPullback.of_hasPullback f k).flip k.isOpenMap
  have : IsDominant (v ∣_ U) := isDominant_fst_of_isPullback_open (isPullback_morphismRestrict v U) U.ι.isOpenMap
  let d := v ∣_ U
  have hd : d ≫ U.ι = (v ⁻¹ᵁ U).ι ≫ v := morphismRestrict_ι ..
  have hdom : IsDominant (d ≫ g) := by unfold d; infer_instance
  obtain ⟨w⟩ := (d ≫ g).denseRange.nonempty
  refine ⟨_,u,by unfold u; infer_instance,by unfold u; infer_instance,by unfold u; infer_instance,
    G,hu,v ⁻¹ᵁ U,⟨w.val,w.property⟩,hv.saturated_preimage hs,?_,W,sm,pr,integ,dim,big,d ≫ g,hdom,?_,?_⟩
  · rw [← Scheme.Hom.comp_preimage,sq,Scheme.Hom.comp_preimage]
    exact fun _ h => hr h
  · intro T r i j l
    rw [← Category.assoc,← Category.assoc]
    apply hi
    simpa only [Category.assoc,hd] using hv l
  · rw [Category.assoc,eg,← Category.assoc,hd,Category.assoc,← Category.assoc v,sq.symm,
      Category.assoc,hπ]

#print axioms fibred_action
#print axioms pull_window
end Positive.Whole.Component51
end
