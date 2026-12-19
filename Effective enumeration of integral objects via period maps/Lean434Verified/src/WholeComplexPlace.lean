import WholeComplexNode
import EmbeddingCover

/-! # Constructing the whole certificate at any one complex place

Only algebraic windows change their structure morphisms. There is no
claim that a field automorphism of ℂ preserves holomorphic maps. The
relative closed immersion is retained over an arbitrary base.
-/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] NormalModification.qc

section Relative
variable {S T T' Z X Y : Scheme.{0}} {b : T ⟶ S} {p : Y ⟶ S} {i : T' ⟶ T}
  {z : Z ⟶ T} {a : Z ⟶ Y} {u : X ⟶ Z} {π : X ⟶ T'}

/-- Retain the *relative* immersion in the complex fibre; no hypothesis
about the absolute diagonal of `S` is necessary. -/
theorem node_relative_closed_baseChange (e : z ≫ b = a ≫ p)
    [IsClosedImmersion (pullback.lift z a e)] (sq : IsPullback u π z i)
    (ec : π ≫ i ≫ b = (u ≫ a) ≫ p) : IsClosedImmersion (pullback.lift π (u ≫ a) ec) := by
  let t := pullback.fst (i ≫ b) p
  let v := pullback.snd (i ≫ b) p
  have he : (t ≫ i) ≫ b = v ≫ p := (Category.assoc _ _ _).trans pullback.condition
  let f := pullback.lift _ _ he
  have outer : IsPullback f t (pullback.fst b p) i := by
    refine IsPullback.mk' (pullback.lift_fst ..) ?_ ?_
    · intro W x y hf ht
      apply pullback.hom_ext ht
      simpa only [f,Category.assoc,pullback.lift_snd] using congrArg (· ≫ pullback.snd b p) hf
    · intro W x y hx
      have eg : y ≫ i ≫ b = (x ≫ pullback.snd b p) ≫ p := by
        rw [← Category.assoc,← hx,Category.assoc,pullback.condition,Category.assoc]
      refine ⟨pullback.lift _ _ eg,?_,pullback.lift_fst ..⟩
      apply pullback.hom_ext
      · simp only [f,t,Category.assoc,pullback.lift_fst,pullback.lift_fst_assoc,hx]
      · simp only [f,v,Category.assoc,pullback.lift_snd]
  have comm : u ≫ pullback.lift z a e = pullback.lift π (u ≫ a) ec ≫ f := by
    apply pullback.hom_ext
    · simp only [f,t,Category.assoc,pullback.lift_fst,pullback.lift_fst_assoc,sq.w]
    · simp only [f,v,Category.assoc,pullback.lift_snd]
  have s : IsPullback u (pullback.lift π (u ≫ a) ec) (pullback.lift z a e) f := by
    refine IsPullback.of_bot ?_ comm outer
    rw [pullback.lift_fst, pullback.lift_fst]
    exact sq
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) s inferInstance
end Relative

variable {S X : Scheme.{0}} {D : Atlas S} {π : X ⟶ Sp ℂ} {α : X ⟶ D.U}
open Positive.PlaceFiber

/-- A change of complex scalar structure does not touch a single arrow,
component of the cover, or the open. The canonical line is compared by
algebraic base change along the inverse automorphism. -/
theorem ComplexWindow.postiso {B : AtlasAction D α π} {R : X.Opens}
    (h : ComplexWindow B R) (e : Sp ℂ ≅ Sp ℂ) : ComplexWindow (B.compBase e.hom) R := by
  obtain ⟨V,q,hf,het,hs,E,he,U,hn,hu,hle,W,hsm,hpr,hi,hd,hbig,g,hg,hinv,eg⟩ := h
  have hsm' : Smooth (retag W e).π := inferInstanceAs (Smooth (W.π ≫ e.hom))
  have hpr' : IsProjective (retag W e).π := inferInstanceAs (IsProjective (W.π ≫ e.hom))
  let C : AtlasAction D (q ≫ α) (q ≫ π ≫ e.hom) :=
    { act := E.act, source := E.source, unit := E.unit, cocycle := E.cocycle,
      «over» := by simpa only [Category.assoc] using congrArg (· ≫ e.hom) E.over }
  refine ⟨V,q,hf,het,hs,C,he,U,hn,hu,hle,retag W e,hsm',hpr',hi,hd,
    big_canonical_postiso W.π e hbig,g,hg,hinv,?_⟩
  change g ≫ W.π ≫ e.hom = U.ι ≫ q ≫ π ≫ e.hom
  rw [← Category.assoc,eg,Category.assoc,Category.assoc]

variable {Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} [NumberField K] {z : Z ⟶ Sp K}
  {a : Z ⟶ D.U} {A : AtlasAction D a z} {b : Sp K ⟶ S} {u : X ⟶ Z} [GroupoidLaws D]

/-- The embedding need not coincide with the inclusion attached to the
arithmetic code. Only after constructing the entire algebraic window do we
pass back to that inclusion. -/
theorem NormalModification.complex_of_place [LocallyOfFiniteType z] [LocallyOfFiniteType π]
    (M : NormalModification A) {ρ : K →+* ℂ} (sq : IsPullback u π z (Sp.map ρ))
    (N : NormalModification (A.baseChange sq))
    (hm : M.O = z.smoothLocus) (hn : N.O = π.smoothLocus)
    (h : ComplexWindow N.action (N.O.ι.fromNormalization ⁻¹ᵁ N.O)) : M.Complex := by
  obtain ⟨e,he⟩ := extend_complex K ρ
  change e.hom ≫ Sp.map (algebraMap K ℂ) = Sp.map ρ at he
  have ho : u ⁻¹ᵁ M.O = N.O := by rw [hm,hn,smoothLocus_field_pullback sq]
  obtain ⟨v,sn,st⟩ := normalization_open_fieldExtension sq ho
  have hv : (N.action.compBase (Sp.map ρ)).Equivariant M.action v :=
    M.comparison_equivariant N (A.baseChange_equivariant sq) sn.w ho.ge
  have sv : IsPullback v ((N.O.ι.fromNormalization ≫ π) ≫ e.hom)
      (M.O.ι.fromNormalization ≫ z) (Sp.map (algebraMap K ℂ)) := by
    exact st.of_iso (.refl _) (.refl _) e (.refl _) (by simp) (by simp) (by simp) (by simp [he])
  apply (M.complex_iff_cartesian (N.action.compBase e.hom) sv hv).mpr
  rw [← Scheme.Hom.comp_preimage, sn.w, Scheme.Hom.comp_preimage, ho]
  exact h.postiso e

/-- Use any one chosen complex embedding on all nodes. All geometric
hypotheses here refer to the actual fibre product with the original atlas. -/
theorem complex_patches_of_place [IsAffineHom D.p] [LocallyOfFiniteType D.p] (ρ : K →+* ℂ)
    (h : ∀ {Y : Scheme.{0}} {y : Y ⟶ Sp ℂ} {c : Y ⟶ D.U}
      (ec : y ≫ Sp.map ρ ≫ b = c ≫ D.p)
      [IsAffine Y] [LocallyOfFiniteType y] [AlgebraicGeometry.IsReduced Y]
      [IsClosedImmersion (pullback.lift y c ec)], NodeSaturated D c y →
      ∀ (B : AtlasAction D c y) (N : NormalModification B), N.O = y.smoothLocus →
      ∀ (_C : Positive.Active.Part (N.complex ec)),
        ComplexWindow N.action (N.O.ι.fromNormalization ⁻¹ᵁ N.O)) : ComplexPatches D b := by
  intro W w α e hw hr hd hs ha ht B M hm _
  let i := Sp.map ρ
  let v := pullback.fst w i
  let r := pullback.snd w i
  have sq := IsPullback.of_hasPullback w i
  obtain ⟨haf,hft,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have ec : r ≫ i ≫ b = (v ≫ α) ≫ D.p := by
    rw [← Category.assoc, ← sq.w, Category.assoc, e, Category.assoc]
  have hc := node_relative_closed_baseChange e sq ec
  have := mono_prod_lift_of_relative_closed ec
  obtain ⟨N,hn⟩ := (B.baseChange sq).normal_modification
  obtain ⟨C⟩ := N.exists_part ec (positive_field_pullback sq hd)
  exact M.complex_of_place sq N hm hn (h ec (hs.baseChange sq) _ N hn C)

#print axioms node_relative_closed_baseChange
#print axioms ComplexWindow.postiso
#print axioms NormalModification.complex_of_place
#print axioms complex_patches_of_place
end
end Positive.Whole
