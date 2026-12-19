import DengTensorFiltration
import DengGraphHorizontal
import DengGraphReadChart
import DengGraphWeightDegree

/-! # The derivative of a filtered tensor lift

Tensor lifts are holomorphic in fixed linear probes, as in the graph readings.
A probe killing the central step differentiates such a lift through its value
at the centre: use `tensorBack` to subtract a moving test vanishing on the
moving step. It then suffices to compute on pure graded tensors, using genuine
horizontal sections in each slot. No moving Hodge projection is differentiated.
The final two theorems apply this to `degreeReadings` and `readingHiggs`
on the actual smooth open part, in the same marking and tensor power.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 450000

open Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Twelve.PolarizedDifferential

namespace Positive.Active.Deng.TensorGrading
open HodgeAdapter GraphReadScalar GraphReadChart ImmersedPolarized PathGeneration
open PiTensorProduct

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A moving test vanishing along a family of subspaces computes the normal
component of every section derivative using just the value of the section. -/
private theorem normal_probe {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (P : E → Submodule ℂ W) (x u : E) (l : Dual ℂ W)
    (L : E → Module.End ℂ W) (h0 : L x = LinearMap.id)
    (hd : ∀ v, DifferentiableAt ℂ (fun y ↦ l (L y v)) x)
    (hz : ∀ᶠ y in 𝓝 x, ∀ v ∈ P y, l (L y v) = 0) :
    ∃ a : Dual ℂ W, ∀ s : E → W,
      (∀ b : Dual ℂ W, DifferentiableAt ℂ (fun y ↦ b (s y)) x) →
      (∀ᶠ y in 𝓝 x, s y ∈ P y) → fderiv ℂ (fun y ↦ l (s y)) x u = a (s x) := by
  let b := finBasis ℂ W
  let g := fun i y ↦ l (b i) - l (L y (b i))
  have hg (i) : DifferentiableAt ℂ (g i) x := differentiableAt_const _ |>.sub (hd (b i))
  have hg0 (i) : g i x = 0 := by simp only [g, h0, LinearMap.id_apply, sub_self]
  refine ⟨∑ i, fderiv ℂ (g i) x u • b.coord i, fun s hs hm ↦ ?_⟩
  have he : (fun y ↦ l (s y)) =ᶠ[𝓝 x] fun y ↦ ∑ i, b.coord i (s y) * g i y := by
    filter_upwards [hz, hm] with y hy hyP
    have eq := congrArg (fun w ↦ l w - l (L y w)) (b.sum_repr (s y))
    simp only [map_sum, map_smul, smul_eq_mul, hy _ hyP, sub_zero] at eq
    simpa only [g, Basis.coord_apply, mul_sub, Finset.sum_sub_distrib] using eq.symm
  rw [he.fderiv_eq, fderiv_fun_sum (A := fun i y ↦ b.coord i (s y) * g i y)
    (fun i _ ↦ (hs (b.coord i)).mul (hg i)),
    sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fun_mul (hs (b.coord i)) (hg i), hg0, add_apply,
    smul_apply, smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    zero_mul, add_zero, mul_comm]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {ι : Type} [Fintype ι]
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

/-- A fixed probe of a pure tensor is a continuous multilinear form. -/
private def probeForm (l : Dual ℂ 𝕋) : ContinuousMultilinearMap ℂ (fun _ : ι ↦ V) ℂ := by
  classical
  refine ⟨l.compMultilinearMap (tprod ℂ), ?_⟩
  let b := finBasis ℂ V
  let c := Basis.piTensorProduct (fun _ : ι ↦ b)
  have he (v : ι → V) : l (tprod ℂ v) =
      ∑ j : ι → Fin (finrank ℂ V), (∏ i, b.coord (j i) (v i)) * l (c j) := by
    conv_lhs => rw [← c.sum_repr (tprod ℂ v)]
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, c,
      Basis.piTensorProduct_repr_tprod_apply]
  change Continuous (fun v : ι → V ↦ l (tprod ℂ v))
  simp only [he]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ continuous_const
  exact continuous_finsetProd _ fun i _ ↦
    (b.coord (j i)).toContinuousLinearMap.continuous.comp (continuous_apply i)

variable [DecidableEq ι]

/-- Leibniz rule in fixed probes, without putting a norm on the algebraic tensor power. -/
theorem fderiv_probe_tprod {x : E} {σ : ι → E → V}
    (hσ : ∀ i, DifferentiableAt ℂ (σ i) x) (l : Dual ℂ 𝕋) (u : E) :
    fderiv ℂ (fun y ↦ l (tprod ℂ (fun i ↦ σ i y))) x u =
      ∑ i, l (tprod ℂ (Function.update (fun j ↦ σ j x) i (fderiv ℂ (σ i) x u))) := by
  have hd := hasFDerivAt_pi.mpr fun i ↦ (hσ i).hasFDerivAt
  have he := ((probeForm l).hasFDerivAt _ |>.comp x hd).fderiv
  rw [show (fun y ↦ l (tprod ℂ (fun i ↦ σ i y))) =
      (probeForm l) ∘ (fun y i ↦ σ i y) from rfl, he, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.linearDeriv_apply]
  rfl

omit [DecidableEq ι] in
private theorem tprod_step {B : Flag M} {k : ℤ} {w : ι → ℤ} {v : ι → V}
    (hw : k ≤ ∑ i, w i) (hv : ∀ i, v i ∈ B.fil (w i)) :
    tprod ℂ v ∈ (total ι B).step k := by
  rw [total, tensorHodgeGrading_step, grading_step]
  exact Submodule.subset_span ⟨w, v, hw, hv, rfl⟩

/-- Each pure graded tensor admits a genuine lift whose derivative agrees
with the tensor field modulo the original step. -/
private theorem graded_lift {F : E → Flag M} {x : E}
    (h : Horizontal (fun y ↦ (F y).fil) x) (u : E)
    {k : ℤ} {w : ι → ℤ} {v : ι → V} (hw : k ≤ ∑ i, w i)
    (hv : ∀ i, v i ∈ (F x).grade (w i)) (l : Dual ℂ 𝕋)
    (hl : ∀ z ∈ (total ι (F x)).step k, l z = 0) :
    ∃ s : E → 𝕋, s x = tprod ℂ v ∧
      (∀ b : Dual ℂ 𝕋, DifferentiableAt ℂ (fun y ↦ b (s y)) x) ∧
      (∀ᶠ y in 𝓝 x, s y ∈ (total ι (F y)).step k) ∧
      fderiv ℂ (fun y ↦ l (s y)) x u = l (tensorHiggs ι (lowering F x u) (tprod ℂ v)) := by
  choose σ hσ he hd using fun i ↦ h.lift (w i) (v i) (hv i).1
  have ha (i) := (hσ i).hol.differentiableAt
  have he' : (fun i ↦ σ i x) = v := funext he
  refine ⟨fun y ↦ tprod ℂ (fun i ↦ σ i y),
    congrArg (PiTensorProduct.tprod ℂ (s := fun _ : ι ↦ V)) he', ?_, ?_, ?_⟩
  · intro b
    exact ((probeForm b).hasFDerivAt _ |>.comp x
      (hasFDerivAt_pi.mpr fun i ↦ (ha i).hasFDerivAt)).differentiableAt
  · have hm : ∀ᶠ y in 𝓝 x, ∀ i, σ i y ∈ (F y).fil (w i) :=
      eventually_all.mpr fun i ↦ (hσ i).mem
    exact hm.mono fun _ hy ↦ tprod_step hw hy
  rw [fderiv_probe_tprod ha, he', tensorHiggs_tprod, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff : fderiv ℂ (σ i) x u - lowering F x u (v i) ∈ (F x).fil (w i) := by
    have ht := lowering_degree F x u (w i) (v i) (hv i)
    have hm := ((F x).fil (w i - 1)).sub_mem (hd i u) ht.1
    have hq := lowering_section (F := F) h (hσ i) u
    rw [he i, Q_on_grade _ _ (hv i), ite_eq_left rfl] at hq
    have hz := (projected_zero_iff (F x) hm).mp (by
      rw [map_sub, ← hq, Q_on_grade _ _ ht, ite_eq_left rfl, sub_self])
    rwa [sub_add_cancel] at hz
  rw [← sub_eq_zero, ← map_sub, ← MultilinearMap.map_update_sub]
  apply hl
  apply tprod_step hw
  intro j
  by_cases hj : j = i
  · subst j; rw [Function.update_self]; exact hdiff
  · rw [Function.update_of_ne hj]; exact (hv j).1

variable {d : ℕ} {F : Cn d → Flag M} {x : Cn d} {k : ℤ}
    {s : Cn d → PiTensorProduct ℂ (fun _ : ι ↦ V)}

/-- Normal component formula for *any* weakly differentiable filtered lift.
No holomorphic factorization of the lift is required. -/
theorem fderiv_probe_step (hF : HolAt F x) (h : Horizontal (fun y ↦ (F y).fil) x)
    (hs : ∀ b : Dual ℂ 𝕋, DifferentiableAt ℂ (fun y ↦ b (s y)) x)
    (hm : ∀ᶠ y in 𝓝 x, s y ∈ (total ι (F y)).step k) (u : Cn d)
    (l : Dual ℂ 𝕋) (hl : ∀ z ∈ (total ι (F x)).step k, l z = 0) :
    fderiv ℂ (fun y ↦ l (s y)) x u = l (tensorHiggs ι (lowering F x u) (s x)) := by
  classical
  let : FiniteDimensional ℂ 𝕋 :=
    Module.Finite.of_basis (Basis.piTensorProduct (fun _ : ι ↦ finBasis ℂ V))
  let L := fun y ↦ tensorBack ι (F x) (F y)
  have hd (v : 𝕋) : DifferentiableAt ℂ (fun y ↦ l (L y v)) x :=
    (hol_tensorBack hF (F x).mem_hood (u := fun _ ↦ v)
      (fun _ ↦ regAt_const) l).analyticAt.differentiableAt
  have hz : ∀ᶠ y in 𝓝 x, ∀ v ∈ (total ι (F y)).step k, l (L y v) = 0 := by
    filter_upwards [hF.continuousAt.eventually (F x).hood_mem_nhds] with y hy
    exact fun v hv ↦ hl _ (tensorBack_mem hy hv)
  obtain ⟨a, ha⟩ := normal_probe (fun y ↦ (total ι (F y)).step k) x u l L
    (tensorBack_self ι (F x)) hd hz
  rw [ha s hs hm]
  suffices he : (total ι (F x)).step k ≤
      LinearMap.ker (a - l.comp (tensorHiggs ι (lowering F x u))) from
    sub_eq_zero.mp (LinearMap.mem_ker.mp (he hm.self_of_nhds))
  refine iSup₂_le fun p hp ↦ Submodule.span_le.mpr ?_
  rintro _ ⟨w, v, rfl, hv, rfl⟩
  obtain ⟨t, ht, hdt, hmt, het⟩ := graded_lift h u (w := w) (v := v) hp hv l hl
  rw [ha t hdt hmt, ht] at het
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr het)

section Derivative

/-- The ordinary derivative in fixed tensor coordinates. `tensorFDeriv_probe`
characterizes it without a choice of basis or tensor norm. -/
def tensorFDeriv (v : E → 𝕋) (t : E) : E →ₗ[ℂ] 𝕋 := by
  classical
  let b := Basis.piTensorProduct (fun _ : ι ↦ finBasis ℂ V)
  exact ∑ i, (fderiv ℂ (fun y ↦ b.coord i (v y)) t).toLinearMap.smulRight (b i)

variable {t : E} {v : E → PiTensorProduct ℂ (fun _ : ι ↦ V)}

/-- Testing the tensor derivative with any fixed linear form gives the
Fréchet derivative of that scalar function. -/
theorem tensorFDeriv_probe (hv : ∀ a : Dual ℂ 𝕋, DifferentiableAt ℂ (fun y ↦ a (v y)) t)
    (u : E) (l : Dual ℂ 𝕋) :
    l (tensorFDeriv v t u) = fderiv ℂ (fun y ↦ l (v y)) t u := by
  classical
  let b := Basis.piTensorProduct (fun _ : ι ↦ finBasis ℂ V)
  have he : (fun y ↦ l (v y)) = fun y ↦ ∑ i, b.coord i (v y) * l (b i) := by
    funext y
    simpa only [Basis.coord_apply, map_sum, map_smul, smul_eq_mul] using
      (congrArg l (b.sum_repr (v y))).symm
  rw [he, fderiv_fun_sum (A := fun i y ↦ b.coord i (v y) * l (b i))
    (fun i _ ↦ (hv (b.coord i)).mul (differentiableAt_const _)), sum_apply]
  unfold tensorFDeriv
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smulRight_apply, map_smul, fderiv_fun_mul (hv (b.coord i))
    (differentiableAt_const _), fderiv_fun_const, add_apply, smul_apply, smul_apply,
    Pi.zero_apply, zero_apply, smul_zero, zero_add, smul_eq_mul, smul_eq_mul]
  exact mul_comm _ _

end Derivative

/-- Stronger congruence before projection: the entire error between the
actual derivative and the infinitesimal action belongs to the old step. -/
theorem tensorFDeriv_sub_mem (hF : HolAt F x) (h : Horizontal (fun y ↦ (F y).fil) x)
    (hs : ∀ l : Dual ℂ 𝕋, DifferentiableAt ℂ (fun y ↦ l (s y)) x)
    (hm : ∀ᶠ y in 𝓝 x, s y ∈ (total ι (F y)).step k) (u : Cn d) :
    tensorFDeriv s x u - tensorHiggs ι (lowering F x u) (s x) ∈ (total ι (F x)).step k := by
  let P := (total ι (F x)).step k
  apply (Submodule.Quotient.mk_eq_zero P).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro a
  let l := a.comp P.mkQ
  change l (_ - _) = 0
  rw [map_sub, tensorFDeriv_probe hs, sub_eq_zero]
  apply fderiv_probe_step hF h hs hm u
  intro z hz
  exact (congrArg a ((Submodule.Quotient.mk_eq_zero P).mpr hz)).trans (map_zero a)

/-- Griffiths transversality and the exact action on the associated graded
for any lift on a smooth coordinate chart, in every integral degree. -/
theorem tensorFDeriv_step (hF : HolAt F x) (h : Horizontal (fun y ↦ (F y).fil) x)
    (hs : ∀ l : Dual ℂ 𝕋, DifferentiableAt ℂ (fun y ↦ l (s y)) x)
    (hm : ∀ᶠ y in 𝓝 x, s y ∈ (total ι (F y)).step k) (u : Cn d) :
    tensorFDeriv s x u ∈ (total ι (F x)).step (k - 1) ∧
      (total ι (F x)).proj (k - 1) (tensorFDeriv s x u) =
        tensorHiggs ι (lowering F x u) ((total ι (F x)).proj k (s x)) := by
  let D := total ι (F x)
  let θ := tensorHiggs ι (lowering F x u)
  have hz : s x - D.proj k (s x) ∈ D.step (k + 1) := by
    apply (proj_zero_iff D ((D.step k).sub_mem hm.self_of_nhds
      (D.piece_le_step le_rfl (D.proj_mem k _)))).mp
    rw [map_sub, D.proj_piece k k _ (D.proj_mem k _), ite_eq_left rfl, sub_self]
  have ht : θ (s x - D.proj k (s x)) ∈ D.step k := by
    have ht := tensorHiggs_map_step_le ι (grading (F x)) (lowering_degree F x u) (k + 1)
      (Submodule.mem_map_of_mem hz)
    rwa [add_sub_cancel_right] at ht
  have he : tensorFDeriv s x u - θ (D.proj k (s x)) ∈ D.step k := by
    rw [map_sub] at ht
    simpa only [θ, sub_add_sub_cancel] using
      (D.step k).add_mem (tensorFDeriv_sub_mem hF h hs hm u) ht
  have hg : θ (D.proj k (s x)) ∈ D.piece (k - 1) :=
    tensorHiggs_mem_grade (lowering_degree F x u) (D.proj_mem k _)
  constructor
  · have hm' := (D.step (k - 1)).add_mem (D.step_antitone (by omega) he)
      (D.piece_le_step le_rfl hg)
    rwa [sub_add_cancel] at hm'
  · have he' := D.proj_below (show k - 1 < k by omega) he
    rwa [map_sub, D.proj_piece _ _ _ hg, ite_eq_left rfl, sub_eq_zero] at he'

section Smooth
variable {X : Type} [TopologicalSpace X] [Plots X] {y : X}
    {v : X → PiTensorProduct ℂ (fun _ : ι ↦ V)} {q : X → Flag M} {A : Set X}

/-- Intrinsic differential of a weakly holomorphic tensor representative
in a fixed flat marking. Its coordinates are actual `derHol` derivatives. -/
def tensorDerHol (v : X → 𝕋) (y : X) : Tg y →ₗ[ℂ] 𝕋 := by
  classical
  let b := Basis.piTensorProduct (fun _ : ι ↦ finBasis ℂ V)
  exact ∑ i, (derHol (fun z ↦ b.coord i (v z)) y).smulRight (b i)

/-- On any holomorphic plot the intrinsic differential is the coordinate one. -/
theorem tensorDerHol_plot {c : Cn d → X} (hc : HolAt c x)
    (hv : ∀ a : Dual ℂ 𝕋, HolAt (fun z ↦ a (v z)) (c x)) (u : Cn d) :
    tensorDerHol v (c x) (dHol c x ((tgModel x).symm u)) = tensorFDeriv (v ∘ c) x u := by
  classical
  let b := Basis.piTensorProduct (fun _ : ι ↦ finBasis ℂ V)
  unfold tensorDerHol tensorFDeriv
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, derHol_dHol (hv (b.coord i)) hc]
  exact congrArg (fun a : ℂ ↦ a • b i) (derHol_tgModel_symm ((hv (b.coord i)).comp hc) u)

/-- The intrinsic derivative represents the derivatives of *all* probes,
not just the particular tensor coordinates used in its construction. -/
theorem tensorDerHol_probe (hy : HasDim y d)
    (hv : ∀ a : Dual ℂ 𝕋, HolAt (fun z ↦ a (v z)) y) (u : Tg y) (l : Dual ℂ 𝕋) :
    l (tensorDerHol v y u) = derHol (fun z ↦ l (v z)) y u := by
  obtain ⟨c,hc⟩ := hy
  suffices he : ∀ z ∈ c.target, (∀ a : Dual ℂ 𝕋, HolAt (fun w ↦ a (v w)) (c.symm z)) →
      ∀ t : Tg (c.symm z), l (tensorDerHol v (c.symm z) t) =
        derHol (fun w ↦ l (v w)) (c.symm z) t by
    have hh := he (c y) (c.map_source hc)
    rw [c.left_inv hc] at hh
    exact hh hv u
  intro z hz ha t
  obtain ⟨w, rfl⟩ := ((c.symm.holIsoAt hz).bijective_dHol.comp (tgModel z).symm.bijective).2 t
  have h := c.symm_regAt hz
  have hd (a : Dual ℂ 𝕋) := ((ha a).comp h).analyticAt.differentiableAt
  simp only [Function.comp_apply]
  rw [tensorDerHol_plot h ha, derHol_dHol (ha l) h]
  exact (tensorFDeriv_probe (v := v ∘ c.symm) hd w l).trans
    (derHol_tgModel_symm ((ha l).comp h) w).symm

/-- Intrinsic smooth-point version. `ChartHorizontal` is the original
horizontality of the period map; there is no tensor transversality input. -/
theorem tensorDerHol_step (hy : HasDim y d) (hyA : y ∈ A) (hq : HolAt q y)
    (hh : ChartHorizontal A q) (hv : ∀ a : Dual ℂ 𝕋, HolAt (fun z ↦ a (v z)) y)
    (hm : ∀ᶠ z in 𝓝 y, v z ∈ (total ι (q z)).step k) (u : Tg y) :
    tensorDerHol v y u ∈ (total ι (q y)).step (k - 1) ∧
      (total ι (q y)).proj (k - 1) (tensorDerHol v y u) =
        tensorHiggs ι (differential q y u) ((total ι (q y)).proj k (v y)) := by
  obtain ⟨c,hc⟩ := hy
  have aux (z : Cn d) (hz : z ∈ c.target) (hA : c.symm z ∈ A) (hf : HolAt q (c.symm z))
      (ha : ∀ a : Dual ℂ 𝕋, HolAt (fun w ↦ a (v w)) (c.symm z))
      (ht : ∀ᶠ w in 𝓝 (c.symm z), v w ∈ (total ι (q w)).step k) (t : Tg (c.symm z)) :
      tensorDerHol v (c.symm z) t ∈ (total ι (q (c.symm z))).step (k - 1) ∧
        (total ι (q (c.symm z))).proj (k - 1) (tensorDerHol v (c.symm z) t) =
          tensorHiggs ι (differential q (c.symm z) t)
            ((total ι (q (c.symm z))).proj k (v (c.symm z))) := by
    obtain ⟨w, rfl⟩ := ((c.symm.holIsoAt hz).bijective_dHol.comp (tgModel z).symm.bijective).2 t
    have h := c.symm_regAt hz
    simp only [Function.comp_apply]
    rw [tensorDerHol_plot h ha, differential_chart hz hf (hh c z hz hA)]
    exact tensorFDeriv_step (F := q ∘ c.symm) (s := v ∘ c.symm) (hf.comp h) (hh c z hz hA)
      (fun a ↦ ((ha a).comp h).analyticAt.differentiableAt) (h.continuousAt.eventually ht) w
  have ht := aux (c y) (c.map_source hc)
  rw [c.left_inv hc] at ht
  exact ht hyA hq hv hm u

end Smooth
end Positive.Active.Deng.TensorGrading

/-! ## The actual marked readings on the smooth open part -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge.HodgeGrading

namespace Positive.Active.Deng

/-- At an interior point of the chosen neighbourhood, removing the closed
boundary and restricting the neighbourhood does not lose tangent directions. -/
theorem OffOn.holIsoAt_val_val {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt}
    {p : OffOn D U} (hD : IsClosed D) (hU : U ∈ 𝓝 p.val.val) :
    HolIsoAt (fun q : OffOn D U ↦ q.val.val) p := by
  classical
  let j (z : Y.ratPt) : OffOn D U :=
    if h : z.val.support ∉ D ∧ z ∈ U then ⟨⟨z,h.1⟩,h.2⟩ else p
  have hj (q : OffOn D U) : j q.val.val = q := by
    simp only [j, dite_eq_left (And.intro q.val.property q.property)]
  have ht : Continuous (fun z : Y.ratPt ↦ z.val.support) :=
    Scheme.pt.continuous_support.comp continuous_subtype_val
  have he : id =ᶠ[𝓝 p.val.val] fun z ↦ (j z).val.val := by
    filter_upwards [(hD.isOpen_compl.preimage ht).eventually_mem p.val.property, hU]
      with z hd hu
    exact congrArg (fun q : OffOn D U ↦ q.val.val) (hj ⟨⟨z,hd⟩,hu⟩).symm
  exact ⟨hol_val_val p, j, regAt_subtype.mpr (regAt_subtype.mpr (regAt_id.congr he)),
    Eventually.of_forall hj, he.symm⟩

end Positive.Active.Deng

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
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
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ)
local notation "u₊" => r.graphGradeRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "Δ" => D.boundary.divisor
local notation "E₊" => Flat (σ₊) E₀

open Deng.GraphReadChart Deng.TensorGrading ImmersedPolarized Q478.Twelve.PolarizedDifferential
variable {U : Set D.Z.ratPt}
local notation "Cₖ" k => r.degreeReadings h D n k U
local notation "∂₊" => tensorDerHol (ι := T₊) (V := E₀) (X := OffOn Δ U)

namespace ResolvedPluckerChart
variable {r h D} (I : r.ResolvedPluckerChart h D) {p : OffOn D.boundary.divisor U} {k : ℤ}

set_option maxHeartbeats 14000000 in
/-- Differentiate any holomorphic representative in the actual graph marking.
Only its projection at the centre is needed to identify the resulting reading. -/
theorem degree_lift_derivative (hi : p.val.val ∈ I.domain) (hU : U ∈ 𝓝 p.val.val)
    {v : OffOn Δ U → E₊} (hv : ∀ l : Dual ℂ (E₊), HolAt (fun q ↦ l (v q)) p)
    (hm : ∀ᶠ q in 𝓝 p, v q ∈ (Cₖ k).step I q) {z : E₊}
    (he : (Cₖ k).proj I p (v p) = (Cₖ k).read I p hi z) (w : Tg p) :
    (∂₊) v p w ∈ (Cₖ (k - 1)).step I p ∧
      (Cₖ (k - 1)).proj I p ((∂₊) v p w) = (Cₖ (k - 1)).read I p hi
        (r.readingHiggs h D n (U := U) p (dHol (fun q : OffOn Δ U ↦ q.val.val) p w) z) := by
  have := D.smooth
  have := D.integral
  let a := fun q : OffOn Δ U ↦ q.val.val
  have ha : HolAt a p := hol_val_val p
  have hy := (OffOn.holIsoAt_val_val (p := p) D.active_snc.isClosed hU).hasDim_iff.mpr
    (D.Z.π.hasDim_an p.val.val)
  have hf : HolAt I.patch.flag (a p) := I.patch.hol hi.1
  have hh : ChartHorizontal {p} (I.patch.flag ∘ a) :=
    ChartHorizontal.comp I.patch.horizontal I.opened I.patch.hol (p := a) (D := {p})
      (by rintro _ rfl; exact ha) (by rintro _ rfl; exact hi.1)
  obtain ⟨ht, hp⟩ := tensorDerHol_step (ι := T₊) (V := E₀) (X := OffOn Δ U)
    (v := v) (q := I.patch.flag ∘ a) (k := k) hy (Set.mem_singleton p) (hf.comp ha) hh hv hm w
  refine ⟨ht, hp.trans ?_⟩
  rw [differential_comp hf ha, LinearMap.comp_apply]
  exact (congrArg (tensorHiggs (T₊) (differential I.patch.flag (a p) (dHol a p w))) he).trans
    (I.read_higgs n (U := U) (p := p) hi (dHol a p w) z).symm

set_option maxHeartbeats 14000000 in
/-- The original `LiftAt` supplies a single representative working for every
ambient tangent direction; the next projection is the actual stored Higgs action. -/
theorem degree_liftAt_derivative (hi : p.val.val ∈ I.domain) (hU : U ∈ 𝓝 p.val.val)
    {s : OffOn Δ U → E₊} (hs : (Cₖ k).LiftAt s p) :
    ∃ v : OffOn Δ U → E₊, (∀ l : Dual ℂ (E₊), HolAt (fun q ↦ l (v q)) p) ∧
      (∀ᶠ q in 𝓝 p, ∀ hq : q.val.val ∈ I.domain,
        v q ∈ (Cₖ k).step I q ∧ (Cₖ k).proj I q (v q) = (Cₖ k).read I q hq (s q)) ∧
      ∀ u : Tg p.val.val, ∃ w : Tg p, dHol (fun q : OffOn Δ U ↦ q.val.val) p w = u ∧
        (∂₊) v p w ∈ (Cₖ (k - 1)).step I p ∧
        (Cₖ (k - 1)).proj I p ((∂₊) v p w) =
          (Cₖ (k - 1)).read I p hi (r.readingHiggs h D n (U := U) p u (s p)) := by
  obtain ⟨v,hv,ht⟩ := hs I hi
  refine ⟨v, hv, ht, fun u ↦ ?_⟩
  have hm : ∀ᶠ q in 𝓝 p, v q ∈ (Cₖ k).step I q := by
    filter_upwards [ht, (hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi)]
      with q hq hqi
    exact (hq hqi).1
  obtain ⟨w,rfl⟩ := (OffOn.holIsoAt_val_val (p := p) D.active_snc.isClosed hU).bijective_dHol.2 u
  exact ⟨w, rfl, I.degree_lift_derivative n (U := U) (p := p) (k := k) (v := v) (z := s p)
    hi hU hv hm (ht.self_of_nhds hi).2 w⟩

end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
