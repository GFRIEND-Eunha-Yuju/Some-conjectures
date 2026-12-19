import TestNormal52Lift

/-! # The equivariant sheet on the given normal modification

An arbitrary open sheet suffices. Neither the whole open of isomorphism nor
the old resolution has to carry an action. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Normal52
open Strict46 Strict49
variable {S X M Y V W : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
  {O : X.Opens} {r : M ⟶ X} [IsIso (r ∣_ O)]
  {A : AtlasAction D a π} {b : M ⟶ D.U} {τ : M ⟶ Sp ℂ} {B : AtlasAction D b τ}
  {p : Y ⟶ X} {j : O.toScheme ⟶ Y} {m : M ⟶ Y}
  {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ}

/-- Equivariance of the lifted sheet needs no saturation assumption on `O`:
on each arrow the two given endpoints already lie there. -/
theorem lift_equivariant (hb : B.Equivariant A r) {C : AtlasAction D c ρ}
    {w : W ⟶ O.toScheme} (hc : C.Equivariant A (w ≫ O.ι)) :
    C.Equivariant B (w ≫ sectionOver r O) := by
  intro T s x y h
  have sq := sectionOver_cartesian r O
  have t : sectionOver r O ≫ r = O.ι := sq.w.trans (Category.id_comp _)
  have k : Carries A.act s ((x ≫ w ≫ sectionOver r O) ≫ r) (y ≫ w ≫ O.ι) := by
    rw [Category.assoc,Category.assoc,t]; exact hc h
  obtain ⟨z,hz,ez⟩ := hb.lift_carries k
  have eq : z = y ≫ w ≫ sectionOver r O := by
    apply unique_over_open sq (i := y ≫ w)
    · rw [ez,Category.assoc]
    · rw [Category.assoc,Category.assoc,t,Category.assoc]
  rwa [eq] at hz

/-- The extension on the pullback is unique before completing the missing
components. The old finite étale map need not be surjective. -/
theorem extend_sheet [GroupoidLaws D] [AlgebraicGeometry.IsNoetherian M]
    (hn : nnNormal M) (hd : Dense ((r ⁻¹ᵁ O : M.Opens) : Set M)) (hb : B.Equivariant A r)
    (hp : IsPullback j (𝟙 _) p O.ι) (hm : m ≫ p = r)
    (e : V ⟶ Y) [IsFinite e] [Etale e] (σ : V ⟶ Sp ℂ) [Smooth σ] [QuasiCompact σ]
    (d : W ⟶ V) [IsOpenImmersion d] (w : W ⟶ O.toScheme) (eq : d ≫ e = w ≫ j)
    (C : AtlasAction D c ρ) (hc : C.Equivariant A (w ≫ O.ι)) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ M) (_ : IsFinite q) (_ : Etale q) (_ : Surjective q)
      (L : AtlasAction D (q ≫ b) (q ≫ τ)) (_ : L.Equivariant B q)
      (l : W ⟶ Z), IsOpenImmersion l ∧ C.Equivariant L l ∧ l ≫ q = w ≫ sectionOver r O := by
  obtain ⟨U,hU,i,hi,di,ei,_⟩ := Normal51.clopen_support σ d
  let e₀ := U.ι ≫ e
  obtain ⟨l,hl,dl,ll,_,h⟩ := lift_dense hn hd hp hm e₀ (U.ι ≫ σ) i w (by rw [← Category.assoc,ei,eq])
  let q := pullback.snd e₀ m
  have he : C.Equivariant B (l ≫ q) := by rw [h]; exact lift_equivariant hb hc
  have := @isReduced_of_isReduced_stalk M (by
    intro x
    have : IsDomain (M.presheaf.stalk x) := (hn x).1
    infer_instance)
  have := Smooth.isReduced q
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have := QuasiCompact.compactSpace_of_compactSpace q
  have : AlgebraicGeometry.IsNoetherian (pullback e₀ m) := {}
  obtain ⟨L,⟨hL,hc'⟩,_⟩ := Etale50.extend B q l C ll he
  obtain ⟨K,_,_,hf,het,hs,G,hG,hIn,_⟩ := hL.complete rfl
  refine ⟨_,_,hf,het,hs,G,hG,l ≫ coprod.inl,by infer_instance,?_,?_⟩
  · intro T s x y z
    simpa only [Category.assoc] using hIn (hc' z)
  · rw [Category.assoc,coprod.inl_desc]; exact h
end Positive.TheoremSix.Isolated.Normal52
