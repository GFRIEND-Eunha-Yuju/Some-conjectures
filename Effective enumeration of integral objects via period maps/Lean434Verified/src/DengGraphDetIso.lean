import DengGraphGradeGlobal
import DengGraphNorm

/-! # The two determinant lines in a resolved chart

The graph blocks and the corrected graded blocks live in different tensor
products. Their normalized generators give coordinates on the respective
lines, even over a boundary point. The chart changes below are restrictions
of the actual tensor maps, not transports defined via those coordinates.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.Active.SelectedFrame.Restriction.ResolvedPluckerChart
open PathGeneration Higgs.Plucker PureFrameTate
open Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open Deng Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top

/-- Restrict an ambient equivalence carrying one generator to a multiple of
another. The multiple is automatically nonzero. -/
private def restrictSpan {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {u : U} {v : W} {c : ℂ} (e : U ≃ₗ[ℂ] W) (hu : u ≠ 0) (he : e u = c • v) :
    (ℂ ∙ u) ≃ₗ[ℂ] (ℂ ∙ v) :=
  e.ofSubmodules _ _ (by
    have hc : c ≠ 0 := fun h ↦ (e.map_ne_zero_iff.mpr hu) (by rw [he, h, zero_smul])
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, he,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)])

variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {r : F.Restriction} {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} {h : PureFrameGrading.Compatible b G F.A F.q}
    {Y A : SchFT ℂ} {j : P.O ⟶ Y} {π : A ⟶ P.O} {m : ℕ}
    {D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m}
    (I K : r.ResolvedPluckerChart h D) (n : ℕ) {p : D.Z.ratPt}

local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
local notation "δ₊" => graphSizes n (S₊) (r.graphStepRanks h)
local notation "σ₊" => sizeAt n (weight (S₊)) (r.graphGradeRanks h)

/-- The graph generator, with the factorials of the step ranks removed. -/
def graphDetGen (p : D.Z.ratPt) : Flat (δ₊) E₀ :=
  blockScale (δ₊) • graphTensor n (S₊) I.graphStepRanks_eq (I.patch.flag p)

/-- The corrected graded generator, normalized using its own block sizes. -/
def gradeDetGen (hi : p ∈ I.domain) : Flat (σ₊) E₀ :=
  blockScale (σ₊) • corrected n (I.in_graph hi) I.graphStepRanks_eq
    (I.graphGradeFrames hi) (r.graphOrders h)

theorem graphDetGen_ne (hi : p ∈ I.domain) : I.graphDetGen n p ≠ 0 :=
  blockScale_graphTensor_ne_zero n (S₊) I.graphStepRanks_eq (I.in_graph hi)

theorem gradeDetGen_ne (hi : p ∈ I.domain) : I.gradeDetGen n hi ≠ 0 :=
  smul_ne_zero (blockScale_ne_zero _) (corrected_ne n (I.in_graph hi) I.graphStepRanks_eq
    (I.graphGradeFrames hi) (r.graphOrders h))

/-- Scalar representatives in the graph line. -/
def graphDetRep (hi : p ∈ I.domain) : ℂ ≃ₗ[ℂ] (ℂ ∙ I.graphDetGen n p) :=
  LinearEquiv.toSpanNonzeroSingleton ℂ _ _ (I.graphDetGen_ne n hi)

/-- Scalar representatives in the graded line. -/
def gradeDetRep (hi : p ∈ I.domain) : ℂ ≃ₗ[ℂ] (ℂ ∙ I.gradeDetGen n hi) :=
  LinearEquiv.toSpanNonzeroSingleton ℂ _ _ (I.gradeDetGen_ne n hi)

theorem graphDetRep_val (hi : p ∈ I.domain) (z : ℂ) :
    (I.graphDetRep n hi z).val = z • I.graphDetGen n p := rfl

theorem gradeDetRep_val (hi : p ∈ I.domain) (z : ℂ) :
    (I.gradeDetRep n hi z).val = z • I.gradeDetGen n hi := rfl

/-- Identify only the two lines by preserving the normalized scalar coordinate. -/
def graphDetIso (hi : p ∈ I.domain) : (ℂ ∙ I.graphDetGen n p) ≃ₗ[ℂ] (ℂ ∙ I.gradeDetGen n hi) :=
  (I.graphDetRep n hi).symm.trans (I.gradeDetRep n hi)

theorem graphDetIso_rep (hi : p ∈ I.domain) (z : ℂ) :
    I.graphDetIso n hi (I.graphDetRep n hi z) = I.gradeDetRep n hi z := by
  rw [graphDetIso, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem graphDetIso_apply (hi : p ∈ I.domain) (v : ℂ ∙ I.graphDetGen n p) (z : ℂ)
    (hv : v.val = z • I.graphDetGen n p) :
    (I.graphDetIso n hi v).val = z • I.gradeDetGen n hi := by
  have e : v = I.graphDetRep n hi z := Subtype.ext hv
  rw [e, graphDetIso_rep, gradeDetRep_val]

section Change
variable (hi : p ∈ I.domain) (hk : p ∈ K.domain)

theorem graphDetGen_change :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap) (I.graphDetGen n p) =
      I.positiveFactor K p ^ n • K.graphDetGen n p := by
  rw [graphDetGen, graphDetGen, map_smul,
    I.positive_transport K n hi hk I.graphStepRanks_eq K.graphStepRanks_eq, smul_comm]

theorem gradeDetGen_change :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap) (I.gradeDetGen n hi) =
      I.positiveFactor K p ^ n • K.gradeDetGen n hk := by
  rw [gradeDetGen, gradeDetGen, map_smul, I.graded_transport K n hi hk I.graphStepRanks_eq
    K.graphStepRanks_eq (I.graphGradeFrames hi) (K.graphGradeFrames hk) (r.graphOrders h), smul_comm]

/-- Change of marking restricted to the graph line. -/
def graphDetChange : (ℂ ∙ I.graphDetGen n p) ≃ₗ[ℂ] (ℂ ∙ K.graphDetGen n p) :=
  restrictSpan (u := I.graphDetGen n p) (v := K.graphDetGen n p) (c := I.positiveFactor K p ^ n)
    (PiTensorProduct.congr (fun _ : Slots (δ₊) ↦ I.change K hi.1 hk.1))
    (I.graphDetGen_ne n hi) (I.graphDetGen_change K n hi hk)

/-- Change of marking restricted to the graded line. -/
def gradeDetChange : (ℂ ∙ I.gradeDetGen n hi) ≃ₗ[ℂ] (ℂ ∙ K.gradeDetGen n hk) :=
  restrictSpan (u := I.gradeDetGen n hi) (v := K.gradeDetGen n hk) (c := I.positiveFactor K p ^ n)
    (PiTensorProduct.congr (fun _ : Slots (σ₊) ↦ I.change K hi.1 hk.1))
    (I.gradeDetGen_ne n hi) (I.gradeDetGen_change K n hi hk)

theorem graphDetChange_val (v : ℂ ∙ I.graphDetGen n p) :
    (I.graphDetChange K n hi hk v).val =
      PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap) v.val := rfl

theorem gradeDetChange_val (v : ℂ ∙ I.gradeDetGen n hi) :
    (I.gradeDetChange K n hi hk v).val =
      PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap) v.val := rfl

theorem graphDetChange_rep (z : ℂ) :
    I.graphDetChange K n hi hk (I.graphDetRep n hi z) =
      K.graphDetRep n hk (z * I.positiveFactor K p ^ n) := by
  apply Subtype.ext
  rw [graphDetChange_val, graphDetRep_val, map_smul, I.graphDetGen_change K n hi hk,
    smul_smul, graphDetRep_val]

theorem gradeDetChange_rep (z : ℂ) :
    I.gradeDetChange K n hi hk (I.gradeDetRep n hi z) =
      K.gradeDetRep n hk (z * I.positiveFactor K p ^ n) := by
  apply Subtype.ext
  rw [gradeDetChange_val, gradeDetRep_val, map_smul, I.gradeDetGen_change K n hi hk,
    smul_smul, gradeDetRep_val]

/-- The square commutes as linear equivalences on the entire determinant lines. -/
theorem graphDetIso_change :
    (I.graphDetChange K n hi hk).trans (K.graphDetIso n hk) =
      (I.graphDetIso n hi).trans (I.gradeDetChange K n hi hk) := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨z, rfl⟩ := (I.graphDetRep n hi).surjective v
  simp only [LinearEquiv.trans_apply, graphDetChange_rep, graphDetIso_rep, gradeDetChange_rep]

end Change

section Sections
variable [IsOpenImmersion j.hom]
variable {x : {z : D.Z.ratPt // z.val.support ∉ D.boundary.divisor}} (hi : x.val ∈ I.domain)
    (s : (HolSheaf {z : D.Z.ratPt // z.val.support ∉ D.boundary.divisor}).Raw)

/-- `graphSection` is unnormalized, whereas `gradeSection` already includes
its block scale. Apply the graph scale exactly once. -/
theorem graphDetRep_section :
    (I.graphDetRep n hi (I.coefficient n s x)).val = blockScale (δ₊) • I.graphSection n s x := by
  rw [graphDetRep_val, graphDetGen, graphSection, graphValue, smul_comm]

theorem graphDetIso_section :
    (I.graphDetIso n hi (I.graphDetRep n hi (I.coefficient n s x))).val = I.gradeSection n hi s := by
  rw [graphDetIso_rep, gradeDetRep_val, gradeDetGen, gradeSection, gradeValue, smul_comm]

end Sections
end Positive.Active.SelectedFrame.Restriction.ResolvedPluckerChart
end
