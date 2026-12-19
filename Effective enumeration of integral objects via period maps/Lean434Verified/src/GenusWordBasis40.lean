import DengBoundaryMetricFrame

/-! # Fixed-degree boundary words from arbitrary quotient columns

At each punctured point, the projected quotient bases assemble into a basis
of the entire marked space. Restrict its tensor basis to the given degree,
then transport it to the actual filtered reading space. No metric bounds or
monodromy assumptions are needed for this algebraic step.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
open Higgs.Plucker Deng.GradeDet

namespace Deng.BoundaryMetric
open private word_span from DengBoundaryMetricFrame

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} (Q : Flag M)

/-- Independent bases of the grades concatenate to a basis, so their words
of any fixed weight remain independent in the tensor power. -/
private theorem basis_of_grade_words {S : Finset ℤ} (hs : M.steps ⊆ S) {l : ↥S → ℕ}
    (e : ∀ p : ↥S, Fin (l p) → V)
    (hb : ∀ p, LinearIndependent ℂ (e p) ∧ Submodule.span ℂ (Set.range (e p)) = Q.grade p.val)
    (ι : Type) [Fintype ι] (d : ℤ) :
    ∃ B : Basis (Words l ι d) ℂ ((tensorHodgeGrading ι (HodgeAdapter.grading Q)).piece d),
      ∀ w, (B w).val = PiTensorProduct.tprod ℂ (fun i ↦ e (w.val i).1 (w.val i).2) := by
  have hg (p : ↥S) (i : Fin (l p)) : e p i ∈ Q.grade p.val := by
    rw [← (hb p).2]
    exact Submodule.subset_span (Set.mem_range_self i)
  let a : (Σ p, Fin (l p)) → V := fun j ↦ e j.1 j.2
  have ha : LinearIndependent ℂ a := by
    refine Fintype.linearIndependent_iff.mpr fun u hu ↦ ?_
    rintro ⟨p,i⟩
    have he : Q.Q p.val (∑ j, u j • a j) = ∑ j, u ⟨p,j⟩ • e p j := by
      unfold a
      rw [Fintype.sum_sigma, map_sum, Finset.sum_eq_single p]
      · simp only [map_sum, map_smul, Q_on_grade Q _ (hg _ _), ite_true]
      · intro q _ hq
        have hn : p.val ≠ q.val := fun h ↦ hq (Subtype.ext h.symm)
        simp [Q_on_grade Q _ (hg _ _), hn]
      · simp
    refine Fintype.linearIndependent_iff.mp (hb p).1 (fun j ↦ u ⟨p,j⟩) ?_ i
    rw [← he, hu, map_zero]
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range a) := by
    intro v _
    rw [← Q.sum_Q v]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    let p' : ↥S := ⟨p, hs hp⟩
    have hsub : Set.range (e p') ⊆ Set.range a := by
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨p',i⟩,rfl⟩
    apply Submodule.span_mono hsub
    rw [(hb p').2]
    exact Q.Q_mem _ _
  let A := Basis.mk ha hsp
  let v : Words l ι d → PiTensorProduct ℂ (fun _ : ι ↦ V) := fun w ↦
    PiTensorProduct.tprod ℂ (fun i ↦ e (w.val i).1 (w.val i).2)
  have hv : LinearIndependent ℂ v := by
    have ht := (Basis.piTensorProduct (fun _ : ι ↦ A)).linearIndependent.comp
      (fun w : Words l ι d ↦ w.val) Subtype.val_injective
    simpa only [Function.comp_def, Basis.piTensorProduct_apply, A, Basis.mk_apply, a, v] using ht
  have heq : Submodule.span ℂ (Set.range v) =
      (tensorHodgeGrading ι (HodgeAdapter.grading Q)).piece d := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      exact tprod_mem_tensorWeightSpace (p := id) (w := fun i ↦ (w.val i).1.val)
        w.property (fun i ↦ hg _ _)
    · refine word_span Q hs (l := l) e ?_ ι d
      intro p z hz
      rw [← (hb p).2] at hz
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
  refine ⟨(Basis.span hv).map (LinearEquiv.ofEq _ _ heq), fun w ↦ ?_⟩
  rw [Basis.map_apply, Basis.span_apply]
  rfl

end Deng.BoundaryMetric

namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent

/-- Evaluate `lift_basis` on the logarithm branch before specializing the marking. -/
private theorem BoxMarking.QuotColumns.grade_basis_at_branch
    {r : F.Restriction} {h : PureFrameGrading.Compatible b G F.A F.q}
    {k n l : ℕ} {a : Cn k ≃ₗ[ℂ] E₀} {A : Finset (Fin n)} {ρ s δ : ℝ}
    {φ : Cn n → P.O.ratPt} {m : r.BoxMarking h a φ A ρ s} {p : ℤ}
    (X : m.QuotColumns δ p l) (hδ : 0 < δ) (hle : δ ≤ ρ) {t : Cn n} (ht : t ∈ sncBox A δ) :
    let Q := m.q (logBranch A t)
    let e := fun i ↦ Q.Q p (m.gaugeAt (logBranch A t) (X.v i t))
    LinearIndependent ℂ e ∧ Submodule.span ℂ (Set.range e) = Q.grade p := by
  simpa only [BoxMarking.QuotColumns.lift, logProjection_branch ht] using
    X.lift_basis hδ hle (logBranch_mem ht)

open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "I₀" => r.generalChart h D
open Higgs.Plucker.BaseGauge

variable (x : D.Z.ratPt)
local notation "Aₓ" => normalAxes (GeneralChart.n (I₀ x)) (CrossingChart.dim (GeneralChart.C (I₀ x)))
local notation "zₓ" => fun y ↦ logBranch (Aₓ) (GeneralChart.t (I₀ x) y)
local notation "Qₓ" => r.boundaryFlag h D x
local notation "lₓ" => r.boundaryRank h D x
variable (W : Set D.Z.ratPt)
local notation "Sₓ" => r.boundarySteps h D x
local notation "Jₓ" => r.boundaryWords h D x
open Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
local notation "s₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "w₊" => weight (s₊)
local notation "u₊" => r.graphGradeRanks h
variable (n : ℕ) (d : ℤ)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "Cᵈ" => r.degreeReadings h D n d W
local notation "Lₓ" => r.boundaryStore h D x W n
local notation "J₊" => Jₓ (T₊) d
local notation "incₐ" => onActive D W

/-- The prescribed quotient columns, with the original gauge and projection
at each letter, give a basis of every actual degree-reading fibre near `x`. -/
theorem boundaryWords_basis_of_quotColumns
    {δ : ↥(Sₓ) → ℝ}
    (X : ∀ p : ↥(Sₓ), (I₀ x).m.QuotColumns (δ p) p.val (lₓ p.val))
    (hδ : ∀ p, 0 < δ p) (hle : ∀ p, δ p ≤ (I₀ x).C.radius) :
    ∀ᶠ q in punctOn Δ x W, ∃ B : Basis (J₊) ℂ ((Cᵈ).valueSpace (incₐ q)),
      ∀ j, (B j).val = Lₓ (incₐ q) (PiTensorProduct.tprod ℂ (fun i ↦
        (Qₓ q.val.val).Q (j.val i).1.val
          ((I₀ x).m.gaugeAt ((zₓ) q.val.val)
            ((X (j.val i).1).v (j.val i).2 ((I₀ x).t q.val.val))))) := by
  let I := I₀ x
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  have hz := eventually_all.mpr fun p : ↥(Sₓ) ↦ hn.eventually (I.zone_mem (hδ p))
  filter_upwards [hn.eventually (I.C.open_patch.eventually_mem I.C.mem_patch), hz] with q hp hq
  let e (p : ↥(Sₓ)) (i : Fin (lₓ p.val)) :=
    (Qₓ q.val.val).Q p.val (I.m.gaugeAt ((zₓ) q.val.val) ((X p).v i (I.t q.val.val)))
  have hb (p : ↥(Sₓ)) : LinearIndependent ℂ (e p) ∧
      Submodule.span ℂ (Set.range (e p)) = (Qₓ q.val.val).grade p.val := by
    let q' : OffOn Δ (I.zone (δ p)) := ⟨q.val, hq p⟩
    have ht : I.t q.val.val ∈ sncBox (normalAxes I.n I.C.dim) (δ p) :=
      I.zone_off (Set.Subset.refl _) q'
    have hproj := (X p).grade_basis_at_branch (hδ p) (hle p) ht
    dsimp only [e, I, boundaryFlag]
    dsimp only [I] at hproj
    with_reducible exact hproj
  obtain ⟨B,hB⟩ := BoundaryMetric.basis_of_grade_words (Qₓ q.val.val) (S := Sₓ)
    (Finset.Subset.refl _) (l := fun p ↦ lₓ p.val) e hb (T₊) d
  let L := Lₓ (incₐ q)
  have he := r.boundaryStore_mem_iff h D x W n d (q := incₐ q) q.val.property hp
  let store := L.submoduleMap ((tensorHodgeGrading (T₊) (HodgeAdapter.grading (Qₓ q.val.val))).piece d)
  have heq : Submodule.map L.toLinearMap
      ((tensorHodgeGrading (T₊) (HodgeAdapter.grading (Qₓ q.val.val))).piece d) =
      (Cᵈ).valueSpace (incₐ q) := by
    ext z
    obtain ⟨u,rfl⟩ := L.surjective z
    constructor
    · rintro ⟨v,hv,heq⟩
      have hvu : v = u := L.injective heq
      exact (he u).mpr (hvu ▸ hv)
    · intro hu
      exact ⟨u, (he u).mp hu, rfl⟩
  refine ⟨B.map (store.trans (LinearEquiv.ofEq _ _ heq)), fun j ↦ ?_⟩
  rw [Basis.map_apply]
  exact congrArg L (hB j)

end SelectedFrame.Restriction
end Positive.Active
end
