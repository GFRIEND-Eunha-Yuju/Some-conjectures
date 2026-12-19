import TestWhole43Atlas

/-! §4.1, the same varying real fibres after complexification: descent of
Hodge gradings and pairings and identification with the holomorphic flags. -/
noncomputable section
open Filter Set Topology Module AlgebraicGeometry CategoryTheory Bridge434.Cech
open scoped TensorProduct ComplexConjugate
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Q478.Twelve Q478.Twelve.PeriodFrames Q478.Twelve.PolarizedFrames
open Q478.Twelve.CentralPolarization Q478.Twelve.CentralVariation
open Positive.PathGeneration Positive.PathGeneration.FlagIsometry
open Positive.TransportAdapter Positive.HodgeAdapter Positive.Active
open Positive.Active.PureFrameGrading Positive.Active.PureFrameTate
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Whole43

variable {W V G X R I : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
  {M : Model V} [MulAction G (Flag M)] {U : I → Set X} {q : I → X → Flag M}
  {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} (H : Compatible b G U q)

abbrev RealFib (G W : Type) [Group G] [AddCommGroup W] [Module ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W] [MulAction G (Flag M)]
    (U : I → Set X) (q : I → X → Flag M) (i : I) :=
  ↥(fibre ℝ W G ((U i).domRestrict (q i)))

abbrev read43 (G : Type) [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
    [MulAction G (Flag M)] (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (U : I → Set X)
    (q : I → X → Flag M) (i : I) :=
  PureFrameGrading.read b (G := G) (q := (U i).domRestrict (q i))
    (LinearEquiv.refl ℝ (RealFib G W U q i))

/-- The flat pairing on each chart, independent of its point. -/
def form43 (G : Type) [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
    [MulAction G (Flag M)] (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (U : I → Set X)
    (q : I → X → Flag M) (i : I) :=
  twistForm (width M) (centralForm M (read43 G b U q i))

def grading43 (i : I) (x : U i) : HodgeGrading ℂ (ℂ ⊗[ℝ] RealFib G W U q i) :=
  twist (width M) (PeriodHodge.pullGrading (read43 G b U q i)
    ((grading (q i x.val)).centralGrading (H.preserves i x.val x.property)))

theorem polarizes43 (i : I) (x : U i) : Polarizes (form43 G b U q i) (grading43 H i x) :=
  twist_polarizes _ (central_polarizes (q i x.val) _ (H.preserves i _ x.property))

theorem piece43 (i : I) (x : U i) (d : ℤ) (w : ℂ ⊗[ℝ] RealFib G W U q i) :
    w ∈ (grading43 H i x).piece d ↔ ∀ p v, v ∈ (q i x.val).grade p →
      (read43 G b U q i w).val v ∈ (q i x.val).grade (p + (d - width M)) := Iff.rfl

theorem real43 (i : I) (x : U i) (d : ℤ) (w : ℂ ⊗[ℝ] RealFib G W U q i) :
    bar _ w ∈ (grading43 H i x).piece (2 * width M - d) ↔ w ∈ (grading43 H i x).piece d := by
  obtain ⟨n,hr⟩ := H.reality
  have aux (k : ℤ) (u : ℂ ⊗[ℝ] RealFib G W U q i) (hu : u ∈ (grading43 H i x).piece k) :
      bar _ u ∈ (grading43 H i x).piece (2 * width M - k) := by
    rw [piece43] at hu ⊢
    intro p v hv
    have hc := hr i _ x.property
    have ht := hc _ _ (hu _ _ (hc p v hv))
    unfold read43 at ht ⊢
    rw [← read_bar, sigma_sigma, show n - (n - p + (k - width M)) =
      p + (2 * width M - k - width M) by omega] at ht
    exact ht
  refine ⟨fun h => ?_, aux d w⟩
  simpa only [bar_bar, sub_sub_cancel] using aux _ _ h

include H in
theorem form_real43 (i : I) (u v : RealFib G W U q i) :
    conj (form43 G b U q i (1 ⊗ₜ[ℝ] u) (1 ⊗ₜ[ℝ] v)) =
      form43 G b U q i (1 ⊗ₜ[ℝ] u) (1 ⊗ₜ[ℝ] v) := by
  let := finiteDimensional_real b
  obtain ⟨c,hc⟩ := H.realForm
  unfold form43
  rw [twistForm_apply,map_mul,Complex.conj_ofReal]
  congr 1
  change conj (pair M (read43 G b U q i _).val (read43 G b U q i _).val) =
    pair M (read43 G b U q i _).val (read43 G b U q i _).val
  unfold read43
  rw [read_tmul, read_tmul, one_smul, one_smul]
  exact pair_real b hc _ _

private theorem pull_step43 {B D : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup D] [Module ℂ D]
    (a : B ≃ₗ[ℂ] D) (F : HodgeGrading ℂ D) (k : ℤ) :
    (PeriodHodge.pullGrading a F).step k = (F.step k).comap a.toLinearMap := by
  let L := PeriodHodge.pullGrading a F
  apply le_antisymm
  · exact iSup₂_le fun j hj w hw ↦ F.piece_le_step hj hw
  · have h : F.step k ≤ (L.step k).comap a.symm.toLinearMap := by
      refine iSup₂_le fun j hj w hw ↦ L.piece_le_step hj ?_
      change a (a.symm w) ∈ F.piece j
      rwa [a.apply_symm_apply]
    intro w hw
    have he : a.symm (a w) ∈ L.step k := h hw
    rwa [a.symm_apply_apply] at he

/-- One linear coordinate on the entire chart, not an isomorphism chosen at each point. -/
def coord43 (G : Type) [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
    [MulAction G (Flag M)] (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (U : I → Set X)
    (q : I → X → Flag M) (i : I) :
    chartSpace G b U q i ≃ₗ[ℂ] (ℂ ⊗[ℝ] RealFib G W U q i) :=
  (chartEquiv G b U q i).trans (read43 G b U q i).symm

theorem analytic43 (i : I) (o x : U i) :
    let a := coord43 G b U q i
    (∀ p, (flagsAt H i o x.val).fil p = ((grading43 H i x).step p).comap a.toLinearMap) ∧
    (∀ v w, (modelAt H i o).h v w = form43 G b U q i (a v) (a w)) := by
  dsimp only
  constructor
  · intro p
    rw [flagsAt_fil H i o x.property, grading43, twist_step, pull_step43, centralGrading_step,
      grading_step]
    ext v
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, coord43, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    rfl
  · intro v w
    change twistForm _ (centralForm _ _) v w = _
    unfold form43
    rw [twistForm_apply,twistForm_apply]
    change _ = (sg (width M) : ℂ) * pair M (read43 G b U q i _).val (read43 G b U q i _).val
    simp only [coord43, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl

section Arrows
variable [TopologicalSpace X] [TopologicalSpace R] {s t : R → X} (C : Charts G U q s t)

/-- Scalar extension of the real transport, not a newly chosen complex map. -/
def move43 (W : Type) [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (i j : I) (r : ↥(s ⁻¹' U i ∩ t ⁻¹' U j)) :=
  LinearEquiv.baseChange ℝ ℂ _ _ ((C.span i j).transport ℝ W r).toLinearEquiv

omit [FiniteDimensional ℂ V] in
theorem move_op43 (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (i j : I) (r : ↥(s ⁻¹' U i ∩ t ⁻¹' U j))
    {g : G} (hg : ∀ᶠ y in 𝓝 r.val, g • q i (s y) = q j (t y)) (w : ℂ ⊗[ℝ] RealFib G W U q i) :
    (read43 G b U q j (move43 C W i j r w)).val = (rho b g).conj (read43 G b U q i w).val := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, Submodule.coe_add, map_add, Submodule.coe_add, map_add, hu, hv]
  | tmul c u =>
    unfold move43 read43
    rw [LinearEquiv.baseChange_tmul,read_tmul,read_tmul]
    change c • extend b ((C.span i j).transport ℝ W r u).val = (rho b g).conj (c • extend b u.val)
    rw [(C.span i j).transport_apply ℝ W (g := g) (continuous_subtype_val.continuousAt.eventually hg), map_smul]
    congr 1
    apply LinearMap.ext
    intro v
    obtain ⟨v,rfl⟩ := (rho b g).surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    suffices h : (extend b (conjugateLinear g u.val)).comp (rho b g).toLinearMap =
        (rho b g).toLinearMap.comp (extend b u.val) from DFunLike.congr_fun h v
    apply ext_real b
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rho_in, extend_in]
    change realIn b (g • u.val (g⁻¹ • g • v)) = _
    rw [inv_smul_smul]

/-- Conjugation preserves the grading and the entire flat polarization
on every arrow between the two charts, also off the smooth locus. -/
theorem move_preserves43 (i j : I) (r : ↥(s ⁻¹' U i ∩ t ⁻¹' U j)) :
    let a := move43 C W i j r
    (∀ d w, a w ∈ (grading43 H j ⟨t r.val,r.property.2⟩).piece d ↔
      w ∈ (grading43 H i ⟨s r.val,r.property.1⟩).piece d) ∧
    (∀ v w, form43 G b U q j (a v) (a w) = form43 G b U q i v w) := by
  obtain ⟨g,hg⟩ := C.change i j r.val r.property.1 r.property.2
  have hc := move_op43 C b i j r hg
  dsimp only
  constructor
  · intro d w
    rw [piece43,piece43,hc w]
    dsimp only
    rw [← hg.self_of_nhds]
    constructor
    · intro hw p v hv
      apply (H.change g _ _ _).mp
      have h := hw p _ ((H.change g _ p v).mpr hv)
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at h
      exact h
    · intro hw p v hv
      obtain ⟨u,rfl⟩ := (rho b g).surjective v
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      exact (H.change g _ _ _).mpr (hw p u ((H.change g _ p u).mp hv))
  · intro v w
    unfold form43
    rw [twistForm_apply,twistForm_apply]
    congr 1
    change pair M (read43 G b U q j _).val (read43 G b U q j _).val = _
    rw [hc,hc]
    exact pair_conj (M := M) (N := M) _ (H.iso g) _ _
end Arrows
end Positive.Whole43
#print axioms Positive.Whole43.move_preserves43
#print axioms Positive.Whole43.analytic43
#print axioms Positive.Whole43.real43
#print axioms Positive.Whole43.form_real43
#print axioms Positive.Whole43.polarizes43
