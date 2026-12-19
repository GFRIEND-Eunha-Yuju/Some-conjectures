import CentralPolarization

/-!
# Real polarized period frames in arbitrary weight

The real representation is given on `W`. The identification of its scalar
extension with the polarized space determines the real structure, the complex
representation and the extension of the real centralizers. The moving flag is
only assumed horizontal on its own chart.
-/
noncomputable section
open Filter Topology Set Module
open scoped TensorProduct ComplexConjugate
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Positive.TransportAdapter Positive.HodgeAdapter
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Q478.Twelve.PolarizedFrames
open PeriodFrames CentralPolarization CentralVariation

set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {W V : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)

section ScalarExtension

/-- Canonical conjugation on any complexified real vector space. -/
def bar (W : Type) [AddCommGroup W] [Module ℝ W] :
    (ℂ ⊗[ℝ] W) →ₗ[ℝ] (ℂ ⊗[ℝ] W) :=
  TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id

@[simp] theorem bar_tmul (a : ℂ) (w : W) : bar W (a ⊗ₜ[ℝ] w) = conj a ⊗ₜ[ℝ] w := by
  rw [bar, TensorProduct.map_tmul]; rfl

@[simp] theorem bar_bar (w : ℂ ⊗[ℝ] W) : bar W (bar W w) = w := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul a w => rw [bar_tmul, bar_tmul, starRingEnd_self_apply]

theorem bar_smul (a : ℂ) (w : ℂ ⊗[ℝ] W) : bar W (a • w) = conj a • bar W w := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
  | tmul c w => simp [TensorProduct.smul_tmul']

def realIn (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) : W →ₗ[ℝ] V :=
  (b.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ W 1)

def realPart : V →ₗ[ℝ] W := (TensorProduct.lid ℝ W).toLinearMap.comp
  ((TensorProduct.map Complex.reLm LinearMap.id).comp (b.symm.toLinearMap.restrictScalars ℝ))

def imagPart : V →ₗ[ℝ] W := (TensorProduct.lid ℝ W).toLinearMap.comp
  ((TensorProduct.map Complex.imLm LinearMap.id).comp (b.symm.toLinearMap.restrictScalars ℝ))

def sigma : V →ₗ[ℝ] V := (b.toLinearMap.restrictScalars ℝ).comp
  ((bar W).comp (b.symm.toLinearMap.restrictScalars ℝ))

theorem parts (a c : W) : realPart b (realIn b a + Complex.I • realIn b c) = a ∧
    imagPart b (realIn b a + Complex.I • realIn b c) = c := by
  simp [realPart, imagPart, realIn, TensorProduct.smul_tmul']

private theorem tensor_split (z : ℂ ⊗[ℝ] W) : ∃ a c : W, z = 1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] c := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, c, rfl⟩ := hx
    obtain ⟨u, v, rfl⟩ := hy
    exact ⟨a + u, c + v, by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩
  | tmul z w =>
    refine ⟨z.re • w, z.im • w, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    simp [Complex.real_smul, Complex.re_add_im]

theorem split (v : V) : realIn b (realPart b v) + Complex.I • realIn b (imagPart b v) = v := by
  obtain ⟨z, rfl⟩ := b.surjective v
  obtain ⟨a, c, rfl⟩ := tensor_split z
  have he : b (1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] c) = realIn b a + Complex.I • realIn b c := by
    rw [map_add, show realIn b c = b (1 ⊗ₜ[ℝ] c) from rfl, ← map_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
  rw [he, (parts b a c).1, (parts b a c).2]

theorem ext_real {T S : End ℂ V} (h : ∀ v, T (realIn b v) = S (realIn b v)) : T = S := by
  ext v
  rw [← split b v, map_add, map_add, map_smul, map_smul, h, h]

def extend (T : End ℝ W) : End ℂ V := b.conj (T.baseChange ℂ)

theorem extend_in (T : End ℝ W) (v : W) : extend b T (realIn b v) = realIn b (T v) := by
  change b (T.baseChange ℂ (b.symm (b (1 ⊗ₜ[ℝ] v)))) = b (1 ⊗ₜ[ℝ] T v)
  rw [b.symm_apply_apply, LinearMap.baseChange_tmul]

@[simp] theorem sigma_sigma (v : V) : sigma b (sigma b v) = v := by
  simp [sigma]

theorem sigma_smul (a : ℂ) (v : V) : sigma b (a • v) = conj a • sigma b v := by
  simp [sigma, bar_smul]

@[simp] theorem sigma_in (v : W) : sigma b (realIn b v) = realIn b v := by
  simp [sigma, realIn]

theorem sigma_extend (T : End ℝ W) (v : V) :
    sigma b (extend b T v) = extend b T (sigma b v) := by
  rw [← split b v]
  simp only [map_add, map_smul, sigma_smul, extend_in, sigma_in]

private theorem fixed_real {v : V} (hv : sigma b v = v) : realIn b (realPart b v) = v := by
  have h := split b v
  have he := congrArg (sigma b) h
  rw [map_add, sigma_smul, sigma_in, sigma_in, Complex.conj_I, neg_smul, hv] at he
  have hz : Complex.I • realIn b (imagPart b v) = 0 := by
    have ha := add_left_cancel (h.trans he.symm)
    have hz : (2 : ℂ) • (Complex.I • realIn b (imagPart b v)) = 0 := by
      rw [two_smul]
      exact (congrArg (fun z ↦ z + Complex.I • realIn b (imagPart b v)) ha).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  rwa [hz, add_zero] at h

variable {M : Model V} [FiniteDimensional ℂ V] [FiniteDimensional ℝ W]

/-- On real endomorphisms the trace polarization actually takes real values.
The scalar relating the Hermitian form to its conjugate cancels. -/
theorem pair_real {c : ℂ}
    (hr : ∀ u v, M.h (sigma b u) (sigma b v) = c * conj (M.h u v)) (T S : End ℝ W) :
    conj (pair M (extend b T) (extend b S)) = pair M (extend b T) (extend b S) := by
  let A := adj M (extend b T)
  have ha (v : W) : sigma b (A (realIn b v)) = A (realIn b v) := by
    apply M.ext_left
    intro y
    rw [← sigma_sigma b y, hr]
    unfold A
    rw [adj_h, adj_h, ← sigma_extend, ← hr, sigma_in, sigma_sigma, sigma_sigma]
  let B := (realPart b).comp ((A.restrictScalars ℝ).comp (realIn b))
  have he : adj M (extend b T) = extend b B := by
    apply ext_real b
    intro v
    rw [extend_in]
    exact (fixed_real b (ha v)).symm
  unfold pair
  rw [he, extend, extend, ← LinearEquiv.conj_comp, LinearMap.trace_conj',
    ← LinearMap.baseChange_comp, LinearMap.trace_baseChange]
  exact Complex.conj_ofReal _

end ScalarExtension

variable {G Y : Type} [Group G] [MulAction G Y] [DistribMulAction G W] [SMulCommClass G ℝ W]

def actionReal (W : Type) [AddCommGroup W] [Module ℝ W] [DistribMulAction G W]
    [SMulCommClass G ℝ W] (g : G) : W ≃ₗ[ℝ] W where
  toFun v := g • v
  invFun v := g⁻¹ • v
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  map_add' := smul_add g
  map_smul' c v := smul_comm g c v

/-- The complex action is determined by the real one. -/
def rho (g : G) : V ≃ₗ[ℂ] V :=
  b.symm.trans ((LinearEquiv.baseChange ℝ ℂ W W (actionReal W g)).trans b)

theorem rho_in (g : G) (v : W) : rho b g (realIn b v) = realIn b (g • v) := by
  change b ((LinearEquiv.baseChange ℝ ℂ W W (actionReal W g)) (b.symm (b (1 ⊗ₜ[ℝ] v)))) = _
  rw [b.symm_apply_apply, LinearEquiv.baseChange_tmul]; rfl

/-- Original real Hodge data in arbitrary weight. The group need only preserve
the form and transform the filtration. There is no marking on the commutant. -/
structure Datum (G Y : Type) [Group G] [MulAction G Y] [DistribMulAction G W]
    [SMulCommClass G ℝ W] (M : Model V) where
  flag : Y → Flag M
  weight : ℤ
  reality : ∀ y i v, v ∈ (flag y).grade i → sigma b v ∈ (flag y).grade (weight - i)
  realForm : ∃ c : ℂ, ∀ u v, M.h (sigma b u) (sigma b v) = c * conj (M.h u v)
  iso : ∀ (g : G) u v, M.h (rho b g u) (rho b g v) = M.h u v
  equiv : ∀ (g : G) y i v, rho b g v ∈ (flag (g • y)).fil i ↔ v ∈ (flag y).fil i

variable {M : Model V} {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} (D : Datum b G Y M)

namespace Datum

theorem grade_change (g : G) {y z : Y} (h : g • y = z) (i : ℤ) (v : V) :
    rho b g v ∈ (D.flag z).grade i ↔ v ∈ (D.flag y).grade i := by
  subst z
  constructor
  · intro hv
    refine ⟨(D.equiv g y i v).mp hv.1, fun u hu ↦ ?_⟩
    exact (D.iso g u v).symm.trans (hv.2 _ ((D.equiv g y _ _).mpr hu))
  · intro hv
    refine ⟨(D.equiv g y i v).mpr hv.1, fun u hu ↦ ?_⟩
    obtain ⟨w, rfl⟩ := (rho b g).surjective u
    exact (D.iso g w v).trans (hv.2 _ ((D.equiv g y _ _).mp hu))

end Datum

variable {E Z B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {L : PeriodLocal.Model E G Y Z B} {S : Set E} (P : Patches L S)

section RealChart
variable (b)

def operators (i : S) : Set (End ℂ V) :=
  (fun g : G ↦ (rho b g).toLinearMap) '' chartFixers G ((P.U i).domRestrict (P.f i))

abbrev realChart (W : Type) [AddCommGroup W] [Module ℝ W] [DistribMulAction G W]
    [SMulCommClass G ℝ W] (i : S) := fibre ℝ W G ((P.U i).domRestrict (P.f i))

def evaluate (i : S) : realChart P W i →ₗ[ℝ] commutant (operators b P i) where
  toFun T := ⟨extend b T.val, by
    rintro _ ⟨g, hg, rfl⟩
    apply ext_real b
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rho_in, extend_in]
    exact congrArg (realIn b) (T.property g hg v)⟩
  map_add' T U := by
    apply Subtype.ext
    change extend b (T.val + U.val) = extend b T.val + extend b U.val
    apply ext_real b
    intro v
    simp only [LinearMap.add_apply, extend_in, map_add]
  map_smul' a T := by
    apply Subtype.ext
    change extend b (a • T.val) = a • extend b T.val
    apply ext_real b
    intro v
    simp only [LinearMap.smul_apply, extend_in, map_smul]

private theorem rho_parts (g : G) (v : V) :
    realPart b (rho b g v) = g • realPart b v ∧ imagPart b (rho b g v) = g • imagPart b v := by
  have he := congrArg (rho b g) (split b v)
  rw [map_add, map_smul, rho_in, rho_in] at he
  rw [← he]
  exact parts b _ _

/-- Surjectivity on complex commutants, even for an infinite stabilizer. -/
theorem split_commutant (i : S) (T : commutant (operators b P i)) :
    ∃ A B : realChart P W i, T = evaluate b P i A + Complex.I • evaluate b P i B := by
  have hc (g : G) (hg : g ∈ chartFixers G ((P.U i).domRestrict (P.f i))) (v : W) :
      T.val (realIn b (g • v)) = rho b g (T.val (realIn b v)) := by
    have h := DFunLike.congr_fun (T.property _ ⟨g, hg, rfl⟩) (realIn b v)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rho_in] using h
  let A := (realPart b).comp ((T.val.restrictScalars ℝ).comp (realIn b))
  let B := (imagPart b).comp ((T.val.restrictScalars ℝ).comp (realIn b))
  have ha : A ∈ realChart P W i := by
    intro g hg v
    exact (congrArg (realPart b) (hc g hg v)).trans (rho_parts b g _).1
  have hb : B ∈ realChart P W i := by
    intro g hg v
    exact (congrArg (imagPart b) (hc g hg v)).trans (rho_parts b g _).2
  refine ⟨⟨A, ha⟩, ⟨B, hb⟩, Subtype.ext ?_⟩
  change T.val = extend b A + Complex.I • extend b B
  apply ext_real b
  intro v
  rw [LinearMap.add_apply, LinearMap.smul_apply, extend_in, extend_in]
  exact (split b _).symm

/-- The complex commutant is exactly the scalar extension of the real chart fibre. -/
def complexChart (i : S) : (ℂ ⊗[ℝ] ↥(realChart P W i)) ≃ₗ[ℂ] commutant (operators b P i) :=
  LinearEquiv.ofBijective ((evaluate b P i).liftBaseChange ℂ) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨a, c, rfl⟩ := tensor_split z
      rw [map_add, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul] at hz
      have h (v : W) : realIn b (a.val v) + Complex.I • realIn b (c.val v) = 0 := by
        rw [← extend_in, ← extend_in]
        exact DFunLike.congr_fun (congrArg Subtype.val hz) (realIn b v)
      have ha : a = 0 := Subtype.ext (LinearMap.ext fun v ↦
        (parts b _ _).1.symm.trans ((congrArg (realPart b) (h v)).trans (map_zero _)))
      have hc : c = 0 := Subtype.ext (LinearMap.ext fun v ↦
        (parts b _ _).2.symm.trans ((congrArg (imagPart b) (h v)).trans (map_zero _)))
      simp [ha, hc]
    · intro T
      obtain ⟨a, c, rfl⟩ := split_commutant b P i T
      exact ⟨1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] c, by simp⟩)

end RealChart

section Analytic
variable [FiniteDimensional ℂ V]

/-- Outside the open patch use the flag at the centre. This extension is only
used to apply the pointwise invariant-flag lemmas to a total function. -/
def flags (i : S) (y : E) : Flag M := by
  classical
  exact D.flag (if y ∈ Subtype.val '' P.U i then P.F i y else P.f i i)

omit [FiniteDimensional ℂ V] in
theorem flags_eq (i x : S) (hx : x ∈ P.U i) :
    flags D P i =ᶠ[𝓝 x.val] (fun y ↦ D.flag (P.F i y)) := by
  classical
  filter_upwards [(P.baseOpen.isOpenMap_subtype_val _ (P.op i)).mem_nhds
    (show x.val ∈ Subtype.val '' P.U i from ⟨x,hx,rfl⟩)] with y hy
  simp only [flags, ite_eq_left hy]

theorem preserves (i : S) (y : E) : ∀ a ∈ operators b P i, ∀ p v,
    v ∈ (grading (flags D P i y)).piece p → a v ∈ (grading (flags D P i y)).piece p := by
  classical
  rintro _ ⟨g,hg,rfl⟩ p v hv
  have hf : g • (if y ∈ Subtype.val '' P.U i then P.F i y else P.f i i) =
      (if y ∈ Subtype.val '' P.U i then P.F i y else P.f i i) := by
    split
    · rename_i h
      obtain ⟨x,hx,rfl⟩ := h
      exact hg ⟨x,hx⟩
    · exact hg ⟨i,P.mem i⟩
  exact (D.grade_change g hf p v).mpr hv

abbrev original (i : S) : E → Fil V := fun y ↦ (D.flag (P.F i y)).fil

def chartFil (i : S) : E → Fil (normedCommutant (operators b P i)) :=
  fun y ↦ centralFil (toCommutant (operators b P i)) (original D P i y)

/-- One polarized model throughout the patch. Its marking is only local. -/
def chartModel (i : S) : Model (normedCommutant (operators b P i)) :=
  centralModel (toCommutant (operators b P i)) (flags D P i i.val) (preserves D P i _)

theorem chart_positive (i x : S) (hx : x ∈ P.U i) :
    (chartModel D P i).Positive (chartFil D P i x.val) := by
  have h := central_positive (toCommutant (operators b P i)) (flags D P i i.val)
    (preserves D P i _) (flags D P i x.val) (preserves D P i _)
  rw [(flags_eq D P i x hx).self_of_nhds] at h
  exact h

/-- The actual patch needs just horizontality of the original filtration at
this point. No separate lift, rank or regularity assumption on the commutant. -/
theorem chart_variation (i x : S) (hx : x ∈ P.U i) (h : Horizontal (original D P i) x.val) :
    FlagFrameAt (chartFil D P i) x.val ∧ Horizontal (chartFil D P i) x.val ∧
    invisible (chartFil D P i) x.val = invisible (original D P i) x.val := by
  let e := toCommutant (operators b P i)
  have he : original D P i =ᶠ[𝓝 x.val] (fun y ↦ (flags D P i y).fil) :=
    (flags_eq D P i x hx).symm.fun_comp Flag.fil
  have hh := h.congr he
  have hc : (fun y ↦ centralFil e (flags D P i y).fil) =ᶠ[𝓝 x.val] chartFil D P i :=
    he.symm.fun_comp (centralFil e)
  refine ⟨?_, (central_horizontal e (preserves D P i) hh).congr hc,
    (invisible_congr hc).symm.trans ((central_invisible e (preserves D P i) hh).trans
      (invisible_congr he).symm)⟩
  refine flagFrame_of_steps (PeriodHodge.pullGrading e
    ((grading (flags D P i x.val)).centralGrading (preserves D P i _))) ?_ ?_ ?_
  · funext r
    rw [pull_step, central_step e (preserves D P i), ← hc.self_of_nhds]
  · refine Eventually.of_forall fun y p q hp v hv j u hu ↦ ?_
    exact (D.flag (P.F i y)).pos.anti (add_le_add_right hp j) (hv j u hu)
  · intro r
    obtain ⟨A,ha,hm⟩ := central_projections e (preserves D P i) hh r
    apply frame_of_projection ha
    filter_upwards [hm,hc] with y hy ey
    rw [← ey]
    exact hy

/-- A local VHS lift in the upstream sense, for the very same commutant as
on the real chart. -/
theorem chart_lifts (i x : S) (hx : x ∈ P.U i)
    (h : ∀ y ∈ P.U i, Horizontal (original D P i) y.val) :
    (chartModel D P i).Lifts (fun y ↦ (chartModel D P i).orbit (chartFil D P i y))
      (chartFil D P i) x.val := by
  filter_upwards [(P.baseOpen.isOpenMap_subtype_val _ (P.op i)).mem_nhds
    (show x.val ∈ Subtype.val '' P.U i from ⟨x,hx,rfl⟩)] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨chart_positive D P i z hz, (chart_variation D P i z hz (h z hz)).2.1, rfl⟩

end Analytic

section Stalks
variable [CompleteSpace E] [CompleteSpace Z] [Countable G]
  {R N : Type} [TopologicalSpace R] [AddCommGroup N] [Module ℝ N]
  {s t : R → S} {e : S → R} {m : Composition s t}
  (C : FrameCover G W N P.U P.f s t e m)

section Coordinates
variable (b)

def flat (i x : S) (hx : x ∈ P.U i) :
    (ℂ ⊗[ℝ] P.Space W x) ≃ₗ[ℂ] commutant (operators b P i) :=
  (LinearEquiv.baseChange ℝ ℂ _ _ (P.toChart W i x hx).toLinearEquiv).trans (complexChart b P i)

theorem flat_tmul (i x : S) (hx : x ∈ P.U i) (a : ℂ) (w : P.Space W x) :
    (flat b P i x hx (a ⊗ₜ[ℝ] w)).val = a • extend b (P.toChart W i x hx w).val := by
  rw [flat, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, complexChart,
    LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul]
  rfl

theorem flat_bar (i x : S) (hx : x ∈ P.U i) (w : ℂ ⊗[ℝ] P.Space W x) (v : V) :
    (flat b P i x hx (bar _ w)).val (sigma b v) = sigma b ((flat b P i x hx w).val v) := by
  induction w using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, Submodule.coe_add, LinearMap.add_apply, hu, hw]
  | tmul a w =>
    rw [bar_tmul, flat_tmul, flat_tmul, LinearMap.smul_apply, LinearMap.smul_apply,
      sigma_smul, sigma_extend]

theorem parallel_flat (i : S) {x y : S} (hx : x ∈ P.U i) (hy : y ∈ P.U i)
    (p : Path x y) (hp : ∀ a, p a ∈ P.U i) (w : ℂ ⊗[ℝ] P.Space W x) :
    flat b P i y hy (LinearEquiv.baseChange ℝ ℂ _ _ (C.parallel (.mk p)) w) =
      flat b P i x hx w := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul a v =>
    apply Subtype.ext
    rw [LinearEquiv.baseChange_tmul, flat_tmul, flat_tmul, C.parallel_chart _ hx hy p hp]

def moveComplex (r : R) : (ℂ ⊗[ℝ] P.Space W (s r)) ≃ₗ[ℂ] (ℂ ⊗[ℝ] P.Space W (t r)) :=
  LinearEquiv.baseChange ℝ ℂ _ _ (C.move r (s r) (t r) rfl rfl).toLinearEquiv

omit [Countable G] in
private theorem conjugate_extend (g : G) (T : End ℝ W) :
    (extend b (conjugateLinear g T)).comp (rho b g).toLinearMap =
      (rho b g).toLinearMap.comp (extend b T) := by
  apply ext_real b
  intro v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rho_in, extend_in]
  change realIn b (g • T (g⁻¹ • g • v)) = realIn b (g • T v)
  rw [inv_smul_smul]

theorem move_flat (r : R) (i j : S) (hi : s r ∈ P.U i) (hj : t r ∈ P.U j)
    {g : G} (hg : ∀ᶠ a in 𝓝 r, g • P.f i (s a) = P.f j (t a))
    (w : ℂ ⊗[ℝ] P.Space W (s r)) (v : V) :
    (flat b P j (t r) hj (moveComplex P C r w)).val (rho b g v) =
      rho b g ((flat b P i (s r) hi w).val v) := by
  induction w using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, Submodule.coe_add, LinearMap.add_apply, hu, hw]
  | tmul a w =>
    rw [moveComplex, LinearEquiv.baseChange_tmul, flat_tmul, flat_tmul]
    change (a • extend b (P.toChart _ j _ hj (C.move r _ _ rfl rfl w)).val) _ = _
    rw [C.move_chart i j r hi hj hg, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg (a • ·) (DFunLike.congr_fun (conjugate_extend b g _) v)

end Coordinates

variable [FiniteDimensional ℂ V]

def stalkGrading (i x : S) (hx : x ∈ P.U i) : HodgeGrading ℂ (ℂ ⊗[ℝ] P.Space W x) :=
  PeriodHodge.pullGrading (flat b P i x hx)
    ((grading (flags D P i x.val)).centralGrading (preserves D P i _))

def stalkForm (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (M : Model V) (i x : S) (hx : x ∈ P.U i) :=
  centralForm M (flat b P i x hx)

theorem stalk_polarizes (i x : S) (hx : x ∈ P.U i) :
    Polarizes (stalkForm P b M i x hx) (stalkGrading D P i x hx) :=
  central_polarizes (flags D P i x.val) (flat b P i x hx) (preserves D P i _)

include D in
theorem stalk_real (i x : S) (hx : x ∈ P.U i) (w u : P.Space W x) :
    conj (stalkForm P b M i x hx (1 ⊗ₜ[ℝ] w) (1 ⊗ₜ[ℝ] u)) =
      stalkForm P b M i x hx (1 ⊗ₜ[ℝ] w) (1 ⊗ₜ[ℝ] u) := by
  let : FiniteDimensional ℝ W := FiniteDimensional.of_injective (realIn b) (by
    intro v v' h
    have he (a : W) : realPart b (realIn b a) = a := by simpa using (parts b a 0).1
    rw [← he v, h, he])
  obtain ⟨c,hc⟩ := D.realForm
  change conj (pair M (flat b P i x hx _).val (flat b P i x hx _).val) =
    pair M (flat b P i x hx _).val (flat b P i x hx _).val
  rw [flat_tmul, flat_tmul, one_smul, one_smul]
  exact pair_real b hc _ _

theorem mem_piece (i x : S) (hx : x ∈ P.U i) (d : ℤ) (w : ℂ ⊗[ℝ] P.Space W x) :
    w ∈ (stalkGrading D P i x hx).piece d ↔ ∀ p v, v ∈ (D.flag (P.f i x)).grade p →
      (flat b P i x hx w).val v ∈ (D.flag (P.f i x)).grade (p+d) := by
  change (∀ p v, v ∈ (flags D P i x.val).grade p →
    (flat b P i x hx w).val v ∈ (flags D P i x.val).grade (p+d)) ↔ _
  rw [(flags_eq D P i x hx).self_of_nhds]
  rfl

/-- The induced real Hodge structure has weight zero, for every source weight. -/
theorem bar_piece (i x : S) (hx : x ∈ P.U i) (d : ℤ) (w : ℂ ⊗[ℝ] P.Space W x) :
    bar _ w ∈ (stalkGrading D P i x hx).piece (-d) ↔ w ∈ (stalkGrading D P i x hx).piece d := by
  have h (k : ℤ) (z : ℂ ⊗[ℝ] P.Space W x) (hz : z ∈ (stalkGrading D P i x hx).piece k) :
      bar _ z ∈ (stalkGrading D P i x hx).piece (-k) := by
    rw [mem_piece] at hz ⊢
    intro p v hv
    have ht := D.reality (P.f i x) _ _ (hz _ _ (D.reality _ p v hv))
    rw [← flat_bar, sigma_sigma, show D.weight - (D.weight - p + k) = p + -k by omega] at ht
    exact ht
  exact ⟨fun hw ↦ by simpa using h (-d) _ hw, h d w⟩

/-- This identifies the analytic filtration with the real local system after
scalar extension, not just with an abstract space of the same dimension. -/
def coordinates (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (i x : S) (hx : x ∈ P.U i) :=
  (flat b P i x hx).trans (toCommutant (operators b P i)).symm

theorem stalk_step (i x : S) (hx : x ∈ P.U i) (d : ℤ) :
    (stalkGrading D P i x hx).step d = (chartFil D P i x.val d).comap
      (coordinates P b i x hx).toLinearMap := by
  let A := (grading (flags D P i x.val)).centralGrading (preserves D P i _)
  have he : (A.step d).comap (toCommutant (operators b P i)).toLinearMap = chartFil D P i x.val d := by
    rw [central_step _ (preserves D P i), (flags_eq D P i x hx).self_of_nhds]
    rfl
  rw [← he]
  let f := flat b P i x hx
  have ht (z : ℂ ⊗[ℝ] P.Space W x) :
      toCommutant (operators b P i) (coordinates P b i x hx z) = f z :=
    LinearEquiv.apply_symm_apply _ _
  have h : A.step d ≤ ((stalkGrading D P i x hx).step d).comap f.symm.toLinearMap := by
    refine iSup₂_le fun j hj w hw ↦ (stalkGrading D P i x hx).piece_le_step hj ?_
    change f (f.symm w) ∈ A.piece j
    rwa [f.apply_symm_apply]
  apply le_antisymm
  · refine iSup₂_le fun j hj w hw ↦ ?_
    change toCommutant (operators b P i) (coordinates P b i x hx w) ∈ A.step d
    rw [ht]
    exact A.piece_le_step hj hw
  · intro w hw
    change toCommutant (operators b P i) (coordinates P b i x hx w) ∈ A.step d at hw
    rw [ht] at hw
    have hw' : f.symm (f w) ∈ (stalkGrading D P i x hx).step d := h hw
    rwa [f.symm_apply_apply] at hw'

theorem move_piece_iff (r : R) (i j : S) (hi : s r ∈ P.U i) (hj : t r ∈ P.U j)
    (d : ℤ) (w : ℂ ⊗[ℝ] P.Space W (s r)) :
    moveComplex P C r w ∈ (stalkGrading D P j (t r) hj).piece d ↔
      w ∈ (stalkGrading D P i (s r) hi).piece d := by
  obtain ⟨g, hg⟩ := C.charts.change i j r hi hj
  have ht := D.grade_change g hg.self_of_nhds
  rw [mem_piece, mem_piece]
  constructor
  · intro hw p v hv
    apply (ht (p + d) _).mp
    rw [← move_flat b P C r i j hi hj hg]
    exact hw p _ ((ht p v).mpr hv)
  · intro hw p v hv
    obtain ⟨u,rfl⟩ := (rho b g).surjective v
    rw [move_flat b P C r i j hi hj hg]
    exact (ht (p + d) _).mpr (hw p _ ((ht p u).mp hv))

include D in
theorem move_form (r : R) (i j : S) (hi : s r ∈ P.U i) (hj : t r ∈ P.U j)
    (w u : ℂ ⊗[ℝ] P.Space W (s r)) :
    stalkForm P b M j (t r) hj (moveComplex P C r w) (moveComplex P C r u) =
      stalkForm P b M i (s r) hi w u := by
  obtain ⟨g,hg⟩ := C.charts.change i j r hi hj
  have he (z : ℂ ⊗[ℝ] P.Space W (s r)) : (flat b P j (t r) hj (moveComplex P C r z)).val =
      (rho b g).conj (flat b P i (s r) hi z).val := by
    ext v
    obtain ⟨a,rfl⟩ := (rho b g).surjective v
    rw [move_flat b P C r i j hi hj hg, LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change pair M (flat b P j (t r) hj (moveComplex P C r w)).val
    (flat b P j (t r) hj (moveComplex P C r u)).val = _
  rw [he, he]
  exact pair_conj (M := M) (N := M) _ (D.iso g) _ _

include C in
/-- Both the grading and the form are independent of the lift at the point. -/
theorem independent (x i j : S) (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    (∀ d, (stalkGrading D P i x hi).piece d = (stalkGrading D P j x hj).piece d) ∧
    stalkForm P b M i x hi = stalkForm P b M j x hj := by
  have hu : LinearEquiv.baseChange ℝ ℂ _ _ (C.move (e x) x x (C.es x) (C.et x)).toLinearEquiv =
      LinearEquiv.refl ℂ _ := by
    rw [C.move_unit]
    apply LinearEquiv.ext
    intro w
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul a w => rw [LinearEquiv.baseChange_tmul]; rfl
  have ha : ∀ (a z : S) (h₁ : s (e x) = a) (h₂ : t (e x) = z)
      (ha : a ∈ P.U i) (hz : z ∈ P.U j) (w u : ℂ ⊗[ℝ] P.Space W a),
      let T := LinearEquiv.baseChange ℝ ℂ _ _ (C.move (e x) a z h₁ h₂).toLinearEquiv
      (∀ d, T w ∈ (stalkGrading D P j z hz).piece d ↔ w ∈ (stalkGrading D P i a ha).piece d) ∧
      stalkForm P b M j z hz (T w) (T u) = stalkForm P b M i a ha w u := by
    rintro _ _ rfl rfl ha hz w u
    exact ⟨fun d ↦ move_piece_iff D P C _ _ _ ha hz d w, move_form D P C _ _ _ ha hz w u⟩
  specialize ha x x (C.es x) (C.et x) hi hj
  rw [hu] at ha
  constructor
  · intro d
    ext w
    exact ((ha w w).1 d).symm
  · apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro u
    exact (ha w u).2.symm

attribute [local instance] PeriodFrames.discreteGL PeriodFrames.discreteGL_spec

include D in
/-- The form on two flat real sections is locally constant on the frame covering. -/
theorem locally_constant_form (a c : N) :
    IsLocallyConstant (fun z : C.Z.TotalSpace ↦
      let x := C.Z.proj z
      stalkForm P b M x x (P.mem x) (1 ⊗ₜ[ℝ] C.read x z a) (1 ⊗ₜ[ℝ] C.read x z c)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  let i := C.Z.proj z
  have hz : z ∈ (C.Z.localTriv i).source := by
    rw [Bundle.Trivialization.mem_source]
    change C.Z.proj z ∈ C.Z.baseSet i
    rw [C.base]; exact P.mem i
  have hc : ContinuousAt (fun w ↦ (C.Z.localTriv i w).2) z :=
    ((C.Z.localTriv i).continuousAt hz).snd
  have hv : ∀ᶠ w in 𝓝 z, (C.Z.localTriv i w).2 = (C.Z.localTriv i z).2 :=
    hc.eventually ((isOpen_discrete _).eventually_mem (mem_singleton _))
  filter_upwards [C.covering.continuous.continuousAt.eventually
    ((P.op i).eventually_mem (P.mem i)), hv] with w hw he
  have hu (v : N) : flat b P i (C.Z.proj w) hw (1 ⊗ₜ[ℝ] C.read _ w v) =
      flat b P i i (P.mem i) (1 ⊗ₜ[ℝ] C.read i z v) := by
    apply Subtype.ext
    rw [flat_tmul, flat_tmul, C.read_chart i _ hw w rfl, C.read_chart i i (P.mem i) z rfl]
    unfold Charts.readFrame
    rw [he]
  dsimp only
  rw [(independent D P C _ _ i (P.mem _) hw).2]
  change pair M (flat b P i _ hw (1 ⊗ₜ[ℝ] C.read _ w a)).val
    (flat b P i _ hw (1 ⊗ₜ[ℝ] C.read _ w c)).val = _
  rw [hu, hu]
  rfl

include D in
/-- Global flatness on the real local system, without a subdivision or any
assumption of existence of a path in one period chart. -/
theorem parallel_real_form {x y : S} (γ : Path.Homotopic.Quotient x y) (v u : P.Space W x) :
    stalkForm P b M y y (P.mem y) (1 ⊗ₜ[ℝ] C.parallel γ v) (1 ⊗ₜ[ℝ] C.parallel γ u) =
      stalkForm P b M x x (P.mem x) (1 ⊗ₜ[ℝ] v) (1 ⊗ₜ[ℝ] u) := by
  obtain ⟨p⟩ := γ
  let z := C.initial x
  obtain ⟨a,rfl⟩ := (C.read x z.val).surjective v
  obtain ⟨c,rfl⟩ := (C.read x z.val).surjective u
  rw [C.parallel_apply, C.parallel_apply]
  let l := C.covering.liftPath p.toContinuousMap z.val (p.source.trans z.property.symm)
  let q := fun w : C.Z.TotalSpace ↦ let j := C.Z.proj w
    stalkForm P b M j j (P.mem j) (1 ⊗ₜ[ℝ] C.read j w a) (1 ⊗ₜ[ℝ] C.read j w c)
  have aux (w : C.Z.TotalSpace) (j : S) (hj : C.Z.proj w = j) : q w =
      stalkForm P b M j j (P.mem j) (1 ⊗ₜ[ℝ] C.read j w a) (1 ⊗ₜ[ℝ] C.read j w c) := by
    subst j; rfl
  have ht : IsLocallyConstant (q ∘ l) := (locally_constant_form D P C a c).comp_continuous l.continuous
  have h : q (l 1) = q (l 0) := ht.apply_eq_of_preconnectedSpace 1 0
  rw [show l 0 = z.val from C.covering.liftPath_zero _ _ _] at h
  exact (aux _ y (C.covering.monodromy (.mk p) z).property).symm.trans (h.trans (aux _ x z.property))

end Stalks

end Q478.Twelve.PolarizedFrames
