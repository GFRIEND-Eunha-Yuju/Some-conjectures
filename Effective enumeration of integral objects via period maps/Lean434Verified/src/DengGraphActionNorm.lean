import DengTensorHiggsNorm
import DengGraphWeightDegree
import DengGraphReadFree
import DengFilteredAction

/-! # From logarithmic Higgs estimates to actions on all graph degrees

The metric is taken on the projected reading, not on a choice of filtered lift.
A single-fibre estimate can be checked in a moving flat marking. The bound on the
storage space works simultaneously for every degree and does not divide by the
length of the input or by the number of tensor factors.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Deng.GradeDet
open TensorGrading Higgs.Plucker

private theorem tensorHiggs_bound_transport {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {M N : Model E} {Q : Flag M} {R : Flag N}
    {ι : Type} [Fintype ι] [DecidableEq ι] {e : E ≃ₗ[ℂ] E} {θ ψ : Module.End ℂ E}
    (hs : M.steps = N.steps) (hc : Carries e Q R)
    (hi : ∀ u v, N.h (e u) (e v) = M.h u v) (hd : ψ = e.conj θ) {C : ℝ}
    (hb : ∀ x, tensorHodgeNorm R (tensorHiggs ι ψ x) ≤ C * tensorHodgeNorm R x) (x) :
    tensorHodgeNorm Q (tensorHiggs ι θ x) ≤ C * tensorHodgeNorm Q x := by
  have he : e.toLinearMap ∘ₗ θ = ψ ∘ₗ e.toLinearMap := by
    rw [hd]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply]
  have hm := LinearMap.congr_fun (tensorHiggs_natural (fun _ : ι ↦ e.toLinearMap)
    (fun _ ↦ he)) x
  simp only [LinearMap.comp_apply] at hm
  have ht := hb (PiTensorProduct.map (fun _ : ι ↦ e.toLinearMap) x)
  rw [← hm, GraphReadFree.tensorHodgeNorm_transport hs hc hi,
    GraphReadFree.tensorHodgeNorm_transport hs hc hi] at ht
  exact ht

end Deng.GradeDet

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "𝓘" => r.ResolvedPluckerChart h D
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ)
local notation "u₊" => r.graphGradeRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "C₊" => r.positiveCocycle h D
local notation "E₊" => Flat (σ₊) E₀

open Deng.GraphReadChart Deng.TensorGrading ImmersedPolarized Q478.Twelve.PolarizedDifferential
variable {U : Set D.Z.ratPt}
local notation "Cₖ" k => r.degreeReadings h D n k U

variable {y : D.Z.ratPt} {p : OffOn D.boundary.divisor U} {d : ℕ} {s ρ : ℝ}
local notation "N₊" => (Fintype.card (T₊) : ℝ)

namespace ResolvedPluckerChart
variable {r h D} (I : r.ResolvedPluckerChart h D)

/-- Pass an estimate in a flat marking to the storage metric. Only membership
in the marking patch is needed, not membership in its smaller graph hood. -/
private theorem readingHiggs_norm_of_tensor (hi : p.val.val ∈ I.W) (u : Tg p.val.val)
    {C : ℝ} (ht : ∀ x : E₊, tensorHodgeNorm (I.patch.flag p.val.val)
      (tensorHiggs (T₊) (differential I.patch.flag p.val.val u) x) ≤
        C * tensorHodgeNorm (I.patch.flag p.val.val) x) (k : ℤ) (x : E₊) :
    ‖(Cₖ (k-1)).metric p (r.readingHiggs h D n (U := U) p u x)‖ ≤ C * ‖(Cₖ k).metric p x‖ := by
  let J : 𝓘 := (C₊).anchor p.val
  have hj : p.val.val ∈ J.domain := (C₊).mem_anchor p.val
  exact tensorHiggs_bound_transport (ι := T₊) (Q := J.patch.flag p.val.val)
    (R := I.patch.flag p.val.val) (θ := differential J.patch.flag p.val.val u)
    (ψ := differential I.patch.flag p.val.val u) (J.steps_eq.trans I.steps_eq.symm)
    (J.preserves I hj.1 hi).1 (J.preserves I hj.1 hi).2
    (J.graphDifferential_change I hj.1 hi u) ht x

/-- A one-factor bound, in any marking through the point, gives a
bound on the full tensor space. There is no dependence on the total degree. -/
theorem readingHiggs_norm_le (hi : p.val.val ∈ I.W) (u : Tg p.val.val) {K : ℝ}
    (hθ : ∀ v, hodgeNorm (I.patch.flag p.val.val) (differential I.patch.flag p.val.val u v) ≤
      K * hodgeNorm (I.patch.flag p.val.val) v) (k : ℤ) (x : E₊) :
    ‖(Cₖ (k-1)).metric p (r.readingHiggs h D n (U := U) p u x)‖ ≤
      (N₊) * K * ‖(Cₖ k).metric p x‖ :=
  readingHiggs_norm_of_tensor n I (p := p) hi u (C := (N₊) * K)
    (tensorHodgeNorm_tensorHiggs_le (ι := T₊) (I.patch.flag p.val.val)
      (differential I.patch.flag p.val.val u) hθ) k x

open private graphPlot_horizontal from DengGraphHorizontal

/-- Direct tensor Schwarz estimate for every plot lying in one marking.
The constant is independent of the plot, the deleted axes, the direction,
the reading patch, the tensor power and the total degree. -/
theorem uniform_readingHiggs_logVector (a : Cn d) (hs : 0 < s) (hsρ : s < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : Finset (Fin d)) (c : Cn d → D.Z.ratPt),
      HolOn c (logBox B ρ) → Set.MapsTo c (logBox B ρ) I.W →
      ∀ z ∈ logSubbox B s, ∀ {U : Set D.Z.ratPt} (p : OffOn D.boundary.divisor U) (e : c z = p.val.val)
        (i : Fin d) (N : ℕ) (k : ℤ) (x : Flat (sizeAt N (w₊) (u₊)) E₀),
        ‖(r.degreeReadings h D N (k-1) U).metric p (r.readingHiggs h D N (U := U) p
          (dHol' c e ((tgModel z).symm (logVector B a z i))) x)‖ ≤
          (Fintype.card (Factors N (w₊) (u₊)) : ℝ) * K * ‖(r.degreeReadings h D N k U).metric p x‖ := by
  obtain ⟨K,hK,hb⟩ := uniform_tensorHiggs_logVector.{0} I.model a hs hsρ
  refine ⟨K,hK,?_⟩
  intro B c hc hw z hz U p e i N k x
  have hz' := logSubbox_subset hs hsρ hz
  have hi : p.val.val ∈ I.W := e ▸ hw hz'
  refine readingHiggs_norm_of_tensor N I (p := p) hi
    (dHol' c e ((tgModel z).symm (logVector B a z i)))
    (C := (Fintype.card (Factors N (w₊) (u₊)) : ℝ) * K) ?_ k x
  intro v
  rw [I.graphDifferential_plot hi (hc hz') e, ← e]
  exact hb B (I.patch.flag ∘ c) (fun w h ↦ graphPlot_horizontal I (hw h) (hc h))
    z hz i (Factors N (w₊) (u₊)) v

/-- The marking need only describe the plot up to a locally constant
polarized coordinate change. In particular a log box can meet many different
patches, and the change of coordinates need not be bounded in a fixed norm. -/
theorem uniform_readingHiggs_marked (a : Cn d) (hs : 0 < s) (hsρ : s < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : Finset (Fin d)) (Q : Cn d → Flag I.model),
      (∀ z ∈ logBox B ρ, HAt Q z) → ∀ z ∈ logSubbox B s, ∀ (c : Cn d → D.Z.ratPt),
      HolAt c z → ∀ (J : 𝓘), c z ∈ J.W → ∀ e : E₀ ≃ₗ[ℂ] E₀,
      (∀ v w, I.model.h (e v) (e w) = J.model.h v w) →
      (∀ᶠ t in 𝓝 z, Carries e ((J.patch.flag ∘ c) t) (Q t)) →
      ∀ {U : Set D.Z.ratPt} (p : OffOn D.boundary.divisor U) (ep : c z = p.val.val)
        (i : Fin d) (N : ℕ) (k : ℤ) (x : Flat (sizeAt N (w₊) (u₊)) E₀),
        ‖(r.degreeReadings h D N (k-1) U).metric p (r.readingHiggs h D N (U := U) p
          (dHol' c ep ((tgModel z).symm (logVector B a z i))) x)‖ ≤
          (Fintype.card (Factors N (w₊) (u₊)) : ℝ) * K * ‖(r.degreeReadings h D N k U).metric p x‖ := by
  obtain ⟨K,hK,hb⟩ := uniform_tensorHiggs_logVector.{0} I.model a hs hsρ
  refine ⟨K,hK,?_⟩
  intro B Q hQ z hz c hc J hj e hiso he U p ep i N k x
  have hj' : p.val.val ∈ J.W := ep ▸ hj
  refine readingHiggs_norm_of_tensor N J (p := p) hj'
    (dHol' c ep ((tgModel z).symm (logVector B a z i)))
    (C := (Fintype.card (Factors N (w₊) (u₊)) : ℝ) * K) ?_ k x
  intro v
  rw [J.graphDifferential_plot hj' hc ep, ← ep]
  have hd := lowering_marked (F := J.patch.flag ∘ c) (H := Q) (e := e)
    (graphPlot_horizontal J hj hc) (hQ z (logSubbox_subset hs hsρ hz)) hiso he (logVector B a z i)
  exact tensorHiggs_bound_transport (ι := Factors N (w₊) (u₊))
    (Q := (J.patch.flag ∘ c) z) (R := Q z) (J.steps_eq.trans I.steps_eq.symm)
    he.self_of_nhds hiso hd (hb B Q hQ z hz i (Factors N (w₊) (u₊))) v

end ResolvedPluckerChart

/-- The same bound applies to ordered iterates, with no purity or
non-vanishing requirement on the argument. -/
theorem readingHiggs_prod_norm_le (k : ℤ) (l : List (Tg p.val.val)) {K : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ u ∈ l, ∃ I : 𝓘, p.val.val ∈ I.W ∧ ∀ v,
      hodgeNorm (I.patch.flag p.val.val) (differential I.patch.flag p.val.val u v) ≤
        K * hodgeNorm (I.patch.flag p.val.val) v) (x : E₊) :
    ‖(Cₖ (k-l.length)).metric p ((l.map (r.readingHiggs h D n p)).prod x)‖ ≤
      ((N₊) * K) ^ l.length * ‖(Cₖ k).metric p x‖ := by
  induction l with
  | nil => simp
  | cons u l ih =>
    obtain ⟨I,hi,hu⟩ := hθ u List.mem_cons_self
    have ht := ih (fun w hw ↦ hθ w (List.mem_cons_of_mem _ hw))
    have h1 := I.readingHiggs_norm_le n (p := p) hi u hu (k - l.length)
      ((l.map (r.readingHiggs h D n p)).prod x)
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, List.length_cons,
      Nat.cast_add, Nat.cast_one, ← sub_sub, pow_succ', mul_assoc ((N₊) * K)]
    exact h1.trans (mul_le_mul_of_nonneg_left ht (mul_nonneg (Nat.cast_nonneg _) hK))

local notation "p₊" => index n (w₊) (u₊)
/-- On the actual initial determinant section the input is its intrinsic
line length, independently of the storage marking. -/
theorem readingHiggs_prod_length_le (l : List (Tg p.val.val)) {K : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ u ∈ l, ∃ I : 𝓘, p.val.val ∈ I.W ∧ ∀ v,
      hodgeNorm (I.patch.flag p.val.val) (differential I.patch.flag p.val.val u v) ≤
        K * hodgeNorm (I.patch.flag p.val.val) v)
    (v : (HolSheaf (Off D.boundary.divisor)).Rawˣ) :
    ‖(Cₖ ((p₊)-l.length : ℤ)).metric p
        ((l.map (r.readingHiggs h D n p)).prod (r.gradeReading h D n U v.val p))‖ ≤
      ((N₊) * K) ^ l.length * MetricCocycle.length ((r.positiveWeight h D) ^ n) v p.val := by
  rw [← r.gradeReading_length h D n p v]
  exact r.readingHiggs_prod_norm_le h D n (p := p) (p₊) l hK hθ _

variable (k : ℤ) (u : (p : OffOn D.boundary.divisor U) → Tg p.val.val)
local notation "Aᵤ" => (fun p ↦ r.readingHiggs h D n (U := U) p (u p))

/-- Only the differential on the original fibre needs to be controlled.
The marking in this estimate is allowed to depend on the punctured point. -/
theorem readingHiggs_actionNear {K : ℝ}
    (hθ : ∀ᶠ p in punctOn D.boundary.divisor y U, ∃ I : 𝓘, p.val.val ∈ I.W ∧ ∀ v,
      hodgeNorm (I.patch.flag p.val.val) (differential I.patch.flag p.val.val (u p) v) ≤
        K * hodgeNorm (I.patch.flag p.val.val) v)
    (hl : ∀ᶠ p in punctOn D.boundary.divisor y U, ∀ t, (Cₖ k).LiftAt t p →
      (Cₖ (k-1)).LiftAt (fun q ↦ r.readingHiggs h D n (U := U) q (u q) (t q)) p) :
    (Cₖ k).ActionNear (Cₖ (k-1)) y (Aᵤ) := by
  refine FilteredReadings.ActionNear.of_bounded D.active_snc.isClosed (M := (N₊) * K) hl ?_
  filter_upwards [hθ] with p hp x hx
  obtain ⟨I,hi,ht⟩ := hp
  exact I.readingHiggs_norm_le n (p := p) hi (u p) ht k x

/-- Global version: local bounds at the centres, not a global constant. This
constructs a unique morphism of the actual filtered modules with the given
values on the complement. -/
theorem readingHiggs_existsUnique_hom
    (hθ : ∀ y : D.Z.ratPt, ∃ K : ℝ, ∀ᶠ p in punctOn D.boundary.divisor y U, ∃ I : 𝓘,
      p.val.val ∈ I.W ∧ ∀ v, hodgeNorm (I.patch.flag p.val.val)
        (differential I.patch.flag p.val.val (u p) v) ≤ K * hodgeNorm (I.patch.flag p.val.val) v)
    (hl : ∀ p t, (Cₖ k).LiftAt t p →
      (Cₖ (k-1)).LiftAt (fun q ↦ r.readingHiggs h D n (U := U) q (u q) (t q)) p) :
    ∃! f : (Cₖ k).toMod.Hom (Cₖ (k-1)).toMod, ∀ (p : OffOn D.boundary.divisor U) (v : (Cₖ k).stalk p.val.val),
      (Cₖ (k-1)).offValue p (f p.val.val v) = r.readingHiggs h D n (U := U) p (u p) ((Cₖ k).offValue p v) := by
  refine FilteredReadings.IsAction.existsUnique_hom (C := Cₖ k) (C' := Cₖ (k-1)) (A := Aᵤ) ?_
  intro y
  obtain ⟨K,hK⟩ := hθ y
  exact r.readingHiggs_actionNear h D n k u hK (Eventually.of_forall hl)

end SelectedFrame.Restriction
end Positive.Active
end
