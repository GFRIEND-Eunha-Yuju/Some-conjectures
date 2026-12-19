import DengGraphGradeGlobal
import DengGraphHomogeneous
import DengGraphIndices
import DengGraphContraction

/-! # Ordered Higgs contractions of the graph section

The slot set here is the graph one (all positive filtration steps). The index
is computed from the graded ranks. Products are compositions in list order,
so the rightmost operator acts first. No commutativity or rank bound is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open scoped TensorProduct

namespace Positive.Active
open Resolved PathGeneration TransportAdapter HodgeAdapter Higgs.Plucker PureFrameTate ImmersedPolarized
open Deng Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.TensorGrading
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard

namespace SelectedFrame.Restriction.ResolvedPluckerChart
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top

variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {r : F.Restriction} {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} {h : PureFrameGrading.Compatible b G F.A F.q}
    {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom] {π : A ⟶ P.O} {m : ℕ}
    {D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m}
    (I K : r.ResolvedPluckerChart h D) (n : ℕ)

local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
local notation "σ₊" => graphSizes n (S₊) (r.graphStepRanks h)
local notation "T₊" => Slots (σ₊)
local notation "p₊" => index n (weight (S₊)) (r.graphGradeRanks h)
variable {x : {z : D.Z.ratPt // z.val.support ∉ D.boundary.divisor}}

/-- The scalar coefficient does not change the degree of the graph determinant. -/
theorem graphSection_mem (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    I.graphSection n s x ∈ TensorGrading.grade (T₊) (I.patch.flag x.val).grade (p₊) := by
  have hm := I.positive_graphTensor_mem_grade n (d := r.graphStepRanks h) I.graphStepRanks_eq hi
  rw [I.mul_sum_stepDetWeight_eq_index n] at hm
  exact Submodule.smul_mem _ (I.coefficient n s x) hm

private theorem grade_below_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {N : Model W} (Q : Flag N) (hN : N.lo = 0) (k : ℤ) (hk : k < 0) :
    Q.grade k = ⊥ := by
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  rw [Submodule.mem_bot, ← Q.sum_Q v]
  refine Finset.sum_eq_zero fun i hi ↦ (Q_on_grade Q i hv).trans (ite_eq_right ?_)
  exact ne_of_gt (hk.trans_le (hN ▸ (Finset.mem_Icc.mp hi).1 : 0 ≤ i))

section Plot
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    (c : T → D.Z.ratPt) (t : T)

/-- Contract the actual graph section, retaining the original graph slots. -/
def graphContraction (s : (HolSheaf Ω).Raw) (x : Ω) (l : List T) : Flat (σ₊) E₀ :=
  (l.map (tensorHiggs (T₊) ∘ lowering (I.patch.flag ∘ c) t)).prod (I.graphSection n s x)

theorem graphContraction_nil (s : (HolSheaf Ω).Raw) (x : Ω) :
    I.graphContraction n c t s x [] = I.graphSection n s x := rfl

theorem graphContraction_mem (hi : x.val ∈ I.domain) (e : c t = x.val)
    (s : (HolSheaf Ω).Raw) (l : List T) :
    I.graphContraction n c t s x l ∈ TensorGrading.grade (T₊) (I.patch.flag x.val).grade
      (((p₊) : ℤ) - l.length) := by
  have hd : ∀ θ ∈ l.map (lowering (I.patch.flag ∘ c) t), ∀ k,
      ∀ v ∈ (I.patch.flag x.val).grade k, θ v ∈ (I.patch.flag x.val).grade (k - 1) := by
    intro θ hθ
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hθ
    rw [← e]
    exact lowering_degree (I.patch.flag ∘ c) t u
  have ht := tensorHiggs_prod_mem_grade _ hd (I.graphSection_mem n hi s)
  rw [List.length_map, List.map_map] at ht
  exact ht

/-- Strictly past the index, also for zero ranks and the empty tensor product. -/
theorem graphContraction_zero (hi : x.val ∈ I.domain) (e : c t = x.val)
    (s : (HolSheaf Ω).Raw) (l : List T) (hl : (p₊) < l.length) :
    I.graphContraction n c t s x l = 0 := by
  have hm := I.graphContraction_mem n c t hi e s l
  rwa [grade_eq_bot_of_neg (grade_below_zero _ rfl) (sub_neg.mpr (Int.ofNat_lt.mpr hl)),
    Submodule.mem_bot] at hm

end Plot

/-! ## Intrinsic tangent vectors and holomorphic plots -/

private theorem exists_tangent_plot {X : Type} [TopologicalSpace X] [Plots X]
    {y : X} {d : ℕ} (hy : HasDim y d) :
    ∃ (c : Cn d → X) (t : Cn d), HolAt c t ∧ ∃ e : c t = y,
      Function.Surjective (fun u ↦ dHol' c e ((tgModel t).symm u)) := by
  obtain ⟨a, ha⟩ := hy
  have ht := a.map_source ha
  have hs : ∀ z (e : a.symm (a y) = z), Function.Surjective (dHol' a.symm e) := by
    rintro _ rfl
    rw [dHol'_rfl]
    exact (a.symm.holIsoAt ht).bijective_dHol.surjective
  exact ⟨a.symm, a y, a.symm_regAt ht, a.left_inv ha,
    (hs y (a.left_inv ha)).comp (tgModel (a y)).symm.surjective⟩

variable {d : ℕ} {c : Cn d → D.Z.ratPt} {t : Cn d} {p : D.Z.ratPt}

omit [IsOpenImmersion j.hom] in
private theorem sheet_tangent_plot (p : D.Z.ratPt) :
    ∃ (d : ℕ) (c : Cn d → D.Z.ratPt) (t : Cn d), HolAt c t ∧ ∃ e : c t = p,
      Function.Surjective (fun u ↦ dHol' c e ((tgModel t).symm u)) := by
  have := D.smooth
  have := D.integral
  exact ⟨_, exists_tangent_plot (X := D.Z.ratPt) (y := p) (D.Z.π.hasDim_an p)⟩

omit [IsOpenImmersion j.hom] in
private theorem graphPlot_horizontal (hi : c t ∈ I.W) (hc : HolAt c t) :
    Horizontal (fun z ↦ (I.patch.flag (c z)).fil) t := by
  have hh : ChartHorizontal {t} (I.patch.flag ∘ c) :=
    ChartHorizontal.comp I.patch.horizontal I.opened I.patch.hol (p := c) (D := {t})
      (by rintro _ rfl; exact hc) (by rintro _ rfl; exact hi)
  exact hh (RegChart.refl .hol (Cn d)) t (Set.mem_univ _) (Set.mem_singleton t)

omit [IsOpenImmersion j.hom] in
/-- Lowering along a holomorphic plot depends only on the pushed-forward tangent. -/
theorem graphDifferential_plot (hi : p ∈ I.W) (hc : HolAt c t) (e : c t = p) (u : Cn d) :
    differential I.patch.flag p (dHol' c e ((tgModel t).symm u)) =
      lowering (I.patch.flag ∘ c) t u := by
  subst p
  rw [dHol'_rfl, ← LinearMap.comp_apply, ← differential_comp (I.patch.hol hi) hc]
  exact graded_dHol (F := I.patch.flag ∘ c) ((I.patch.hol hi).comp hc)
    (I.graphPlot_horizontal hi hc) u

/-- Intrinsic version, on the complex tangent of the sheet at the same point. -/
def graphTangentContraction (s : (HolSheaf Ω).Raw) (x : Ω) (l : List (Tg x.val)) : Flat (σ₊) E₀ :=
  (l.map (tensorHiggs (T₊) ∘ differential I.patch.flag x.val)).prod (I.graphSection n s x)

theorem graphTangentContraction_nil (s : (HolSheaf Ω).Raw) (x : Ω) :
    I.graphTangentContraction n s x [] = I.graphSection n s x := rfl

theorem graphContraction_eq_tangent (hi : x.val ∈ I.domain) (hc : HolAt c t) (e : c t = x.val)
    (s : (HolSheaf Ω).Raw) (l : List (Cn d)) :
    I.graphContraction n c t s x l = I.graphTangentContraction n s x
      (l.map fun u ↦ dHol' c e ((tgModel t).symm u)) := by
  unfold graphContraction graphTangentContraction
  rw [List.map_map]
  simp only [Function.comp_def, I.graphDifferential_plot hi.1 hc e]

/-- Every ordered list in the actual tangent space lifts to one smooth chart. -/
theorem graphTangentContraction_mem (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw)
    (l : List (Tg x.val)) : I.graphTangentContraction n s x l ∈
      TensorGrading.grade (T₊) (I.patch.flag x.val).grade (((p₊) : ℤ) - l.length) := by
  obtain ⟨d, c, t, hc, e, hs⟩ := sheet_tangent_plot (D := D) x.val
  obtain ⟨w, rfl⟩ := hs.list_map l
  have hm := I.graphContraction_mem n c t hi e s w
  rw [I.graphContraction_eq_tangent n hi hc e s w] at hm
  rwa [List.length_map]

theorem graphTangentContraction_zero (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw)
    (l : List (Tg x.val)) (hl : (p₊) < l.length) : I.graphTangentContraction n s x l = 0 := by
  have hm := I.graphTangentContraction_mem n hi s l
  rwa [grade_eq_bot_of_neg (grade_below_zero _ rfl) (sub_neg.mpr (Int.ofNat_lt.mpr hl)),
    Submodule.mem_bot] at hm

/-! ## Change of marking -/

omit [IsOpenImmersion j.hom] in
/-- The same marking on a germ conjugates the actual polarized differentials. -/
theorem graphDifferential_change (hi : p ∈ I.W) (hk : p ∈ K.W) (v : Tg p) :
    differential K.patch.flag p v = (I.change K hi hk).conj (differential I.patch.flag p v) := by
  have he : ∀ᶠ z in 𝓝 p, Carries (I.change K hi hk) (I.patch.flag z) (K.patch.flag z) := by
    filter_upwards [I.opened.eventually_mem hi, K.opened.eventually_mem hk,
      I.change_germ K hi hk] with z ui uk hE
    rw [← hE ui uk]
    exact (I.preserves K ui uk).1
  obtain ⟨d, c, t, hc, e, hs⟩ := sheet_tangent_plot (D := D) p
  obtain ⟨u, rfl⟩ := hs v
  rw [I.graphDifferential_plot hi hc e u, K.graphDifferential_plot hk hc e u]
  have hct : Tendsto c (𝓝 t) (𝓝 p) := by rw [← e]; exact hc.continuousAt
  exact lowering_marked (F := I.patch.flag ∘ c) (H := K.patch.flag ∘ c)
    (I.graphPlot_horizontal (e.symm ▸ hi) hc) (K.graphPlot_horizontal (e.symm ▸ hk) hc)
    (I.preserves K hi hk).2 (hct.eventually he) u

private theorem map_ordered_higgs {ι U W T : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (e : U ≃ₗ[ℂ] W) (f : T → Module.End ℂ U) (g : T → Module.End ℂ W)
    (hfg : ∀ u, g u = e.conj (f u)) (l : List T) (z : PiTensorProduct ℂ (fun _ : ι ↦ U)) :
    PiTensorProduct.map (fun _ ↦ e.toLinearMap) ((l.map (tensorHiggs ι ∘ f)).prod z) =
      (l.map (tensorHiggs ι ∘ g)).prod (PiTensorProduct.map (fun _ ↦ e.toLinearMap) z) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have hu : e.toLinearMap ∘ₗ f u = g u ∘ₗ e.toLinearMap := by
      rw [hfg u]
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply,
        LinearEquiv.symm_apply_apply]
    have he := tensorHiggs_natural (fun _ : ι ↦ e.toLinearMap) (fun _ ↦ hu)
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, Function.comp_apply]
    exact (LinearMap.congr_fun he _).trans (congrArg (tensorHiggs ι (g u)) ih)

/-- Change of graph chart for an arbitrary ordered list in the intrinsic tangent. -/
theorem graphTangentContraction_glue (hi : x.val ∈ I.domain) (hk : x.val ∈ K.domain)
    (s : (HolSheaf Ω).Raw) (l : List (Tg x.val)) :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap)
      (I.graphTangentContraction n s x l) = K.graphTangentContraction n s x l := by
  unfold graphTangentContraction
  rw [map_ordered_higgs (ι := T₊) (I.change K hi.1 hk.1) (differential I.patch.flag x.val)
    (differential K.patch.flag x.val) (I.graphDifferential_change K hi.1 hk.1) l,
    I.graphSection_glue K n hi hk s]

/-- Different holomorphic parameters are allowed: after pushing forward, the
ordered lists must agree in `Tg x.val`, not merely have the same length. -/
theorem graphContraction_glue {d' : ℕ} {c' : Cn d' → D.Z.ratPt} {t' : Cn d'}
    (hi : x.val ∈ I.domain) (hk : x.val ∈ K.domain)
    (hc : HolAt c t) (hc' : HolAt c' t') (e : c t = x.val) (e' : c' t' = x.val)
    (s : (HolSheaf Ω).Raw) (l : List (Cn d)) (l' : List (Cn d'))
    (hl : (l.map fun u ↦ dHol' c e ((tgModel t).symm u)) =
      (l'.map fun u ↦ dHol' c' e' ((tgModel t').symm u))) :
    PiTensorProduct.map (fun _ ↦ (I.change K hi.1 hk.1).toLinearMap)
      (I.graphContraction n c t s x l) = K.graphContraction n c' t' s x l' := by
  rw [I.graphContraction_eq_tangent n hi hc e, K.graphContraction_eq_tangent n hk hc' e',
    hl, I.graphTangentContraction_glue K n hi hk]

end SelectedFrame.Restriction.ResolvedPluckerChart
end Positive.Active
end
