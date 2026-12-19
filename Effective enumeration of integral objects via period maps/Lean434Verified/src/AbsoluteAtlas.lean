import ComponentCompare
import GenericDescent

/-! # The original atlas after absolute base change to the complex numbers

The base of the new atlas is `Sp ℂ ⨯ S`. The two projections describe its
objects and arrows without a choice of a complex point of `S`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive.PathGeneration

namespace Positive.Active.AbsoluteAtlas
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} (D : Atlas S)

abbrev projection (S : Scheme.{0}) : Sp ℂ ⨯ S ⟶ S := prod.snd

abbrev R₀ : Atlas (Sp ℂ ⨯ S) := D.baseChange (projection S)
abbrev uMap : (R₀ D).U ⟶ D.U := BaseChange.uMap (projection S) D
abbrev rMap : (R₀ D).R ⟶ D.R := BaseChange.rMap (projection S) D

def base : (R₀ D).U ⟶ Sp ℂ := (R₀ D).p ≫ prod.fst

theorem base_compat : (R₀ D).s ≫ base D = (R₀ D).t ≫ base D := by
  rw [base, ← Category.assoc, ← Category.assoc, (R₀ D).over]

theorem base_isPullback : IsPullback (base D) (uMap D)
    (terminal.from (Sp ℂ)) (terminal.from D.U) := by
  have h : IsPullback (base D) (uMap D) (terminal.from (Sp ℂ)) (D.p ≫ terminal.from S) :=
    (IsPullback.of_hasPullback (projection S) D.p).paste_horiz
      (IsPullback.of_hasBinaryProduct' (Sp ℂ) S)
  rwa [terminal.comp_from] at h

@[reassoc] theorem source_map : (R₀ D).s ≫ uMap D = rMap D ≫ D.s :=
  BaseChange.s_map (projection S) D

@[reassoc] theorem target_map : (R₀ D).t ≫ uMap D = rMap D ≫ D.t :=
  BaseChange.t_map (projection S) D

theorem source_isPullback : IsPullback (rMap D) (R₀ D).s D.s (uMap D) :=
  (BaseChange.restrict_isPullback (projection S) (a := D.s ≫ D.p) (b := D.p) D.s rfl).flip

theorem target_isPullback : IsPullback (rMap D) (R₀ D).t D.t (uMap D) :=
  (BaseChange.restrict_isPullback (projection S) D.t D.over.symm).flip

theorem arrow_isPullback : IsPullback ((R₀ D).s ≫ base D) (rMap D)
    (terminal.from (Sp ℂ)) (terminal.from D.R) := by
  have h := (source_isPullback D).flip.paste_horiz (base_isPullback D)
  rwa [terminal.comp_from] at h

theorem obj_affine [IsAffine D.U] : IsAffine (R₀ D).U := by
  have : IsAffineHom (base D) := MorphismProperty.of_isPullback
    (P := @IsAffineHom) (base_isPullback D).flip inferInstance
  exact isAffine_of_isAffineHom (base D)

theorem base_sft [IsAffine D.U] [LocallyOfFiniteType (terminal.from D.U)] :
    IsSFT (base D) := by
  have hs : IsSFT (terminal.from D.U) := {}
  exact MorphismProperty.of_isPullback (P := @IsSFT) (base_isPullback D).flip hs

/-- The finite diagonal gives quasi-compactness and separatedness of the
source. Its local finite type already follows from étaleness. -/
theorem source_sft [QuasiCompact D.p] [IsSeparated D.p] : IsSFT D.s := by
  have hq : QuasiCompact D.s := by
    have h : QuasiCompact (pullback.lift D.s D.t D.over ≫ pullback.fst D.p D.p) := inferInstance
    rwa [pullback.lift_fst] at h
  have hs : IsSeparated D.s := by
    have h : IsSeparated (pullback.lift D.s D.t D.over ≫ pullback.fst D.p D.p) := inferInstance
    rwa [pullback.lift_fst] at h
  exact {}

/-- Only the complex object scheme needs to be separated of finite type.
Its Noetherian topology makes the atlas projection quasi-compact, even for
an arbitrary base scheme. -/
theorem arrow_sft (h : IsSFT (base D)) : IsSFT ((R₀ D).s ≫ base D) := by
  have := QuasiCompact.compactSpace_of_compactSpace (base D)
  have := LocallyOfFiniteType.isLocallyNoetherian (base D)
  have : AlgebraicGeometry.IsNoetherian (R₀ D).U := {}
  have : (R₀ D).U.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (base D)]
    infer_instance
  have := source_sft (R₀ D)
  infer_instance

/-- Comparison with the absolute product used for the closed immersion in `ChartStep`. -/
def objIso : (R₀ D).U ≅ Sp ℂ ⨯ D.U :=
  (base_isPullback D).isoIsPullback _ _ (IsPullback.of_hasBinaryProduct' (Sp ℂ) D.U)

@[reassoc (attr := simp)] theorem objIso_fst : (objIso D).hom ≫ prod.fst = base D :=
  (base_isPullback D).isoIsPullback_hom_fst _ _ (IsPullback.of_hasBinaryProduct' (Sp ℂ) D.U)

@[reassoc (attr := simp)] theorem objIso_snd : (objIso D).hom ≫ prod.snd = uMap D :=
  (base_isPullback D).isoIsPullback_hom_snd _ _ (IsPullback.of_hasBinaryProduct' (Sp ℂ) D.U)

/-- The same product description on actual arrows, including stabilizers. -/
def arrIso : (R₀ D).R ≅ Sp ℂ ⨯ D.R :=
  (arrow_isPullback D).isoIsPullback _ _ (IsPullback.of_hasBinaryProduct' (Sp ℂ) D.R)

@[reassoc (attr := simp)] theorem arrIso_fst :
    (arrIso D).hom ≫ prod.fst = (R₀ D).s ≫ base D :=
  (arrow_isPullback D).isoIsPullback_hom_fst _ _ (IsPullback.of_hasBinaryProduct' (Sp ℂ) D.R)

@[reassoc (attr := simp)] theorem arrIso_snd : (arrIso D).hom ≫ prod.snd = rMap D :=
  (arrow_isPullback D).isoIsPullback_hom_snd _ _ (IsPullback.of_hasBinaryProduct' (Sp ℂ) D.R)

/-- Under the product identifications both endpoint maps act on the original
coordinate only. -/
@[reassoc] theorem arrIso_source :
    (arrIso D).hom ≫ prod.map (𝟙 (Sp ℂ)) D.s = (R₀ D).s ≫ (objIso D).hom := by
  apply prod.hom_ext
  · simp
  · simp [source_map]

@[reassoc] theorem arrIso_target :
    (arrIso D).hom ≫ prod.map (𝟙 (Sp ℂ)) D.t = (R₀ D).t ≫ (objIso D).hom := by
  apply prod.hom_ext
  · simp [base_compat]
  · simp [target_map]

variable [IsAffine D.U] [LocallyOfFiniteType (terminal.from D.U)]

/-- The original complex atlas, with no extra hypotheses on `S` or `D.R`. -/
def J₀ : ComplexAtlas (R₀ D) where
  base := base D
  compat := base_compat D
  objFT := base_sft D
  arrFT := arrow_sft D (base_sft D)

theorem obj_isPullback : IsPullback (J₀ D).base (BaseChange.uMap (projection S) D)
    (terminal.from (Sp ℂ)) (terminal.from D.U) := base_isPullback D

/-- Input for the component comparison and the quotient-model construction. -/
def scalarAtlas : ScalarAtlas D (J₀ D) where
  u := uMap D
  r := rMap D
  base := obj_isPullback D
  target := target_isPullback D
  source := source_map D

/-- A finite modification of any closed node has a finite comparison on
objects *and* arrows. The target square stays Cartesian over the complex
atlas by cancellation of the original target square. -/
theorem finite_comparison {T : Scheme.{0}} {R : Atlas T} (J : ComplexAtlas R)
    {W : SchFT ℂ} {a : W.X ⟶ D.U} (hc : IsClosedImmersion (prod.lift W.π a))
    (w : J.obj ⟶ W) [IsFinite w.hom] (l : R.R ⟶ D.R)
    (tgt : IsPullback l R.t D.t (w.hom ≫ a)) (src : R.s ≫ w.hom ≫ a = l ≫ D.s) :
    ∃ f : J.obj ⟶ (J₀ D).obj, IsFinite f.hom ∧ f.hom ≫ uMap D = w.hom ≫ a ∧
      ∃ b : R.R ⟶ (R₀ D).R, IsFinite b ∧ b ≫ rMap D = l ∧
        b ≫ (R₀ D).s = R.s ≫ f.hom ∧ IsPullback b R.t (R₀ D).t f.hom := by
  obtain ⟨f, hf, hu, _⟩ := (scalarAtlas D).finite_map hc w
  obtain ⟨b, hs, ht, hr⟩ := (scalarAtlas D).arrow_map J f l
    (by rw [hu]; exact tgt.w) (by rw [hu]; exact src)
  have hb : IsPullback b R.t (R₀ D).t f.hom := by
    refine IsPullback.of_right ?_ ht (scalarAtlas D).target
    rw [hr, hu]
    exact tgt
  exact ⟨f, hf, hu, b, MorphismProperty.of_isPullback (P := @IsFinite) hb.flip hf, hr, hs, hb⟩

#print axioms J₀
#print axioms obj_isPullback
#print axioms target_isPullback
#print axioms scalarAtlas
#print axioms finite_comparison
end Positive.Active.AbsoluteAtlas
end
