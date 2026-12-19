import DengBaseLine
import HiggsUnipotentSNC

/-! # From actual filtration frames to the base Griffiths gauge

The comparison is on the whole mixed punctured box. In particular a finite
polynomial in the logarithms, not just a slow bound, is needed here.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open PolyDisc Deng Higgs.Plucker Higgs.Plucker.Unipotent Higgs.Plucker.VolumeBound

namespace Higgs.Plucker.BaseGauge
variable {n : ℕ} {A : Finset (Fin n)} {s ρ : ℝ}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

def logs (A : Finset (Fin n)) (t : Cn n) := ∏ i ∈ A, (1 + |Real.log ‖t i‖|)

theorem one_le_logs (A : Finset (Fin n)) (t : Cn n) : 1 ≤ logs A t := by
  refine (Finset.prod_const_one (s := A) (M := ℝ)).symm.le.trans ?_
  exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun _ _ ↦ le_add_of_nonneg_right (abs_nonneg _)

private theorem log_le {i : Fin n} (hi : i ∈ A) (t : Cn n) :
    ‖Complex.log (t i)‖ / ‖Unipotent.turn‖ ≤ ((1 + Real.pi) / ‖Unipotent.turn‖) * logs A t := by
  have h : 1 + |Real.log ‖t i‖| ≤ logs A t := by
    unfold logs
    rw [← Finset.mul_prod_erase _ _ hi]
    exact le_mul_of_one_le_right (by positivity) (one_le_logs _ _)
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) (norm_nonneg _)
  rw [Complex.log_re,Complex.log_im,add_mul,one_mul]
  exact add_le_add ((le_add_of_nonneg_left zero_le_one).trans h)
    ((Complex.abs_arg_le_pi _).trans (le_mul_of_one_le_right Real.pi_pos.le (one_le_logs A t)))

private theorem poly_le (k : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) {i : Fin n} (hi : i ∈ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Cn n,
      (∑ j ∈ Finset.range k, c j * (‖Complex.log (t i)‖ / ‖Unipotent.turn‖) ^ j) ≤ C * logs A t ^ k := by
  let d := (1 + Real.pi) / ‖Unipotent.turn‖
  have hd : 0 ≤ d := by unfold d; positivity
  let C := ∑ j ∈ Finset.range k, c j * d ^ j
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (pow_nonneg hd _)
  refine ⟨C+1,by positivity,fun t ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lt_add_one C).le
    (pow_nonneg (zero_le_one.trans (one_le_logs A t)) _))
  unfold C
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  calc
    _ ≤ c j * (d * logs A t) ^ j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (log_le hi t) _) (hc j)
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_logs A t)
        (Finset.mem_range.mp hj).le) (mul_nonneg (hc _) (pow_nonneg hd _))

local instance : Algebra ℚ (Module.End ℂ B) := Algebra.compHom _ (algebraMap ℚ ℂ)

/-- Both signs of the logarithmic correction have a fixed polylogarithmic
majorant. There is no dependence on the rate of approach to any face. -/
theorem gaugeBound_logs (T : Fin n → Module.End ℂ B) (A : Finset (Fin n)) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ t, gaugeBound T t A.toList ≤ C * logs A t ^ k := by
  suffices aux : ∀ l : List (Fin n), (∀ i ∈ l, i ∈ A) →
      ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ t, gaugeBound T t l ≤ C * logs A t ^ k from
    aux _ fun _ hi ↦ Finset.mem_toList.mp hi
  intro l hl
  induction l with
  | nil => exact ⟨1,0,one_pos,fun t ↦ by simp [gaugeBound]⟩
  | cons i l ih =>
    obtain ⟨D,m,hD,hd⟩ := ih (fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))
    let k := nilpotencyClass (monodromyLog (T i))
    let c := fun j : ℕ ↦ ‖LinearMap.toContinuousLinearMap
      (show Module.End ℂ B from (j.factorial : ℚ)⁻¹ • (monodromyLog (T i) ^ j))‖
    obtain ⟨C,hC,hc⟩ := poly_le k c (fun j ↦ norm_nonneg _) (hl i (by simp))
    refine ⟨C*D,k+m,mul_pos hC hD,fun t ↦ ?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact mul_le_mul (hc t) (hd t) (gaugeBound_nonneg _ _ _)
      (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (one_le_logs A t)) _))

private theorem of_sq {x y K : ℝ} (hk : 1 ≤ K) (hy : 0 ≤ y) (h : x ^ 2 ≤ K * y ^ 2) :
    x ≤ K * y := by
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans hk) hy)
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide : 2 ≠ (0:ℕ))) (sq_nonneg _))

/-- A comparison in the *ordinary* fixed norm; it does not mention any
Hodge metric or determinant. -/
def Moderate (A : Finset (Fin n)) (ρ : ℝ) (g : Cn n → B ≃ₗ[ℂ] B) : Prop :=
  ∃ (D : ℝ) (k : ℕ), 0 < D ∧ ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∀ x,
    ‖g t x‖ ≤ D * logs A t ^ k * ‖x‖ ∧ ‖(g t).symm x‖ ≤ D * logs A t ^ k * ‖x‖

theorem moderate_gauge {T : Fin n → Module.End ℂ B} (hu : ∀ i, IsNilpotent (T i - 1))
    (A : Finset (Fin n)) (ρ : ℝ) : Moderate A ρ (fun t ↦ gauge A hu (logBranch A t)) := by
  obtain ⟨D,k,hD,hd⟩ := gaugeBound_logs T A
  refine ⟨D,k,hD,Eventually.of_forall fun t x ↦ ?_⟩
  have he := mul_le_mul_of_nonneg_right (hd t) (norm_nonneg x)
  exact ⟨(gauge_bound hu A t x).1.trans he,(gauge_bound hu A t x).2.trans he⟩

theorem hodge_logs {M : Model B} {q : Cn n → Flag M}
    (hq : ∀ z ∈ logBox A ρ, HAt q z) (hs : 0 < s) (hsρ : s < ρ)
    {g : Cn n → B ≃ₗ[ℂ] B} (hg : Moderate A ρ g) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∀ x,
      hlen (q (logBranch A t)) (g t x) ≤ C * logs A t ^ m * ‖x‖ ∧
      ‖x‖ ≤ C * logs A t ^ m * hlen (q (logBranch A t)) (g t x) := by
  obtain ⟨m,C,hC,hb⟩ := hodgeSq_snc_bound hq hs hsρ
  obtain ⟨D,k,hD,hd⟩ := hg
  refine ⟨C*D,m+k,mul_pos (zero_lt_one.trans_le hC) hD,?_⟩
  have hi : interiorBox n s ∈ 𝓝 (0 : Cn n) := open_interiorBox.mem_nhds (fun i ↦ by simpa using hs)
  filter_upwards [hd,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hi] with t ht hx hy x
  have h := hb t (fun i ↦ ⟨(hy i).le,(hx i).2⟩) (g t x)
  rw [Finset.prod_pow] at h
  let K := C * logs A t ^ m
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (one_le_logs A t))
  have hu : hodgeNorm (q (logBranch A t)) (g t x) ≤ K * ‖g t x‖ := by
    apply of_sq hk (norm_nonneg _); rw [hodgeNorm_sq]; exact h.1
  have hl : ‖g t x‖ ≤ K * hodgeNorm (q (logBranch A t)) (g t x) := by
    apply of_sq hk (show 0 ≤ hodgeNorm _ _ from Real.sqrt_nonneg _); rw [hodgeNorm_sq]; exact h.2
  rw [pow_add,mul_mul_mul_comm C D]
  constructor
  · rw [mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left (ht x).1 (zero_le_one.trans hk))
  · have e := (ht (g t x)).2
    rw [LinearEquiv.symm_apply_apply] at e
    rw [mul_comm (C * _),mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left hl (mul_nonneg hD.le
      (pow_nonneg (zero_le_one.trans (one_le_logs A t)) _)))

section Coordinates
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model B} {N : Model V} {Q : Flag M} {C R : Flag N} {d : ℤ → ℕ}

/-- Reindex only when ranks agree. The other branch is never used in a chart. -/
def col (C : Flag N) (u : ∀ p, Fin (d p) → V) (p : ℤ) (i : Fin (stepRank C p)) : V :=
  if h : stepRank C p = d p then u p (finCongr h i) else 0

theorem hol_col {X : Type} [TopologicalSpace X] [Plots X] {x : X}
    {v : X → ∀ p, Fin (d p) → V}
    (hv : ∀ p ∈ N.steps, ∀ i (l : V →ₗ[ℂ] ℂ), HolAt (fun t ↦ l (v t p i)) x) :
    HolAt (fun t ↦ coefficient C (col C (v t))) x := by
  apply hol_coefficient
  intro p hp i l
  by_cases e : stepRank C p = d p
  · simp only [col,dite_eq_left e]; exact hv p hp _ _
  · simp only [col,dite_eq_right e]; exact regAt_const

private theorem scale_coeff (Q : Flag M) (v : ∀ p, Fin (stepRank Q p) → B)
    (w : ∀ p, Fin (stepRank Q p) → ℂ) :
    coefficient Q (fun p i ↦ w p i • v p i) =
      (∏ p ∈ M.steps, ∏ i, w p i) * coefficient Q v := by
  unfold coefficient
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have he : columns Q p (fun i ↦ w p i • v p i) =
      Matrix.of (fun i j ↦ w p j * columns Q p (v p) i j) := by
    ext i j
    simp [columns]
  rw [he,Matrix.det_mul_row]

/-- A polarized change of marking gives the coefficient in the actual chart.
The source basis need not be expressed in any *fixed* positive graph hood. -/
theorem chart_spec (e : B ≃ₗ[ℂ] V) (steps : M.steps = N.steps)
    (he : Carries e Q R) (iso : ∀ u v, N.h (e u) (e v) = M.h u v) (hc : R ∈ C.hood)
    (b : ∀ p, Basis (Fin (d p)) ℂ (Q.fil p)) (w : ∀ p, Fin (d p) → ℂ)
    (v : ∀ p, Fin (d p) → V) (hv : ∀ p ∈ M.steps, ∀ i, v p i = e (w p i • (b p i : B))) :
    ‖∏ p ∈ M.steps, ∏ i, w p i‖ * wedgeLength b =
      ‖coefficient C (col C v)‖ * Real.sqrt (pluckerMetric C R) := by
  have hr : d = stepRank Q := by
    funext p
    exact ((finrank_eq_card_basis (b p)).trans (Fintype.card_fin _)).symm
  subst d
  let h := he.centerRanks Q.mem_hood hc
  have hh := coefficient_marked e h steps Q.mem_hood
    (u := fun p i ↦ w p i • (b p i : B)) (v := col C v)
    (fun p _ i ↦ Submodule.smul_mem _ _ (b p i).property) (by
      intro p hp i
      rw [col,dite_eq_left (h p).symm,← hv p hp i]
      exact congrArg (v p) (Fin.ext rfl))
  rw [scale_coeff] at hh
  rw [← hh,norm_mul,norm_mul,(coefficient_spec Q.mem_hood b).2,
    pluckerMetric_marked h steps he iso hc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  simp only [mul_assoc]

end Coordinates

/-- A uniform estimate even if the bases are specified only as germs. We use
the filter of pairs (point, witnessing basis), not a choice of bases outside
the locus where the filtration has the indicated ranks. -/
theorem wedge_logs {M : Model B} {q : Cn n → Flag M}
    (hq : ∀ z ∈ logBox A ρ, HAt q z) (hs : 0 < s) (hsρ : s < ρ)
    {g : Cn n → B ≃ₗ[ℂ] B} (hg : Moderate A ρ g)
    {d : ℤ → ℕ} {u : Cn n → ∀ p, Fin (d p) → B}
    (hu : ∀ p ∈ M.steps, ∃ v : Fin (d p) → B, LinearIndependent ℂ v ∧
      ∀ i, Tendsto (fun t ↦ u t p i) (𝓝[sncBox A ρ] 0) (𝓝 (v i))) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n),
      ∀ b : ∀ p, Basis (Fin (d p)) ℂ ((q (logBranch A t)).fil p),
      (∀ p ∈ M.steps, ∀ i, (b p i : B) = g t (u t p i)) →
        wedgeLength b ≤ C * logs A t ^ k ∧ (wedgeLength b)⁻¹ ≤ C * logs A t ^ k := by
  let X := (t : Cn n) × {b : ∀ p, Basis (Fin (d p)) ℂ ((q (logBranch A t)).fil p) //
    ∀ p ∈ M.steps, ∀ i, (b p i : B) = g t (u t p i)}
  let f : X → Cn n := fun x ↦ x.1
  let l := Filter.comap f (𝓝[sncBox A ρ] (0 : Cn n))
  have hf : Tendsto f l (𝓝[sncBox A ρ] (0 : Cn n)) := tendsto_comap
  obtain ⟨D,k,hD,hd⟩ := hodge_logs hq hs hsρ hg
  have h := wedgeLength_growth (A := fun x : X ↦ q (logBranch A (f x))) (r := d)
    (fun x ↦ x.2.val) (fun x ↦ g (f x)) (K := fun x ↦ D * logs A (f x) ^ k)
    ((hf.eventually hd).mono fun x hx ↦
      ⟨mul_nonneg hD.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) _),hx⟩) (by
        intro p hp
        obtain ⟨v,hv,ht⟩ := hu p hp
        refine ⟨v,hv,fun i ↦ ((ht i).comp hf).congr' (Eventually.of_forall fun x ↦ ?_)⟩
        dsimp only [Function.comp_apply,f]
        rw [x.2.property p hp i,LinearEquiv.symm_apply_apply])
  obtain ⟨C,hC,hb⟩ := h
  let N := ∑ p ∈ M.steps, d p
  refine ⟨C * D ^ N,k*N,mul_pos hC (pow_pos hD _),?_⟩
  filter_upwards [eventually_comap.mp hb] with t ht b he
  have h' := ht ⟨t,b,he⟩ rfl
  rw [pow_mul,mul_assoc,← mul_pow]
  exact h'

end Higgs.Plucker.BaseGauge

open Higgs.Plucker.BaseGauge
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open GriffithsPatch
attribute [local instance] discreteGL discreteGL_spec SelectedFrame.Restriction.top
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 240000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
    {n : ℕ} {A : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
local notation "E₀" => (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement

namespace BaseChart
variable (U : F.GriffithsPatch P.wholeRefinement) {x : P.O.ratPt} {y : r.V}

def read (hx : x ∈ U.D.c.target) (hy : r.v y = x) : F.C.Z.TotalSpace :=
  U.D.frame r.comparison x hx y hy

def fromSheet (b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V) (hx : x ∈ U.D.c.target) (hy : r.v y = x) :=
  identify U.D.i F.C b (read r U hx hy)

def toSheet (b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V) (hx : x ∈ U.D.c.target) (hy : r.v y = x) :=
  a.trans (fromSheet r U b hx hy).symm

theorem effective_sheet (hx : x ∈ U.D.c.target) (hy : r.v y = x) :
    (∀ p, (U.D.flags h x).fil p = r.markedFil h (fromSheet r U b hx hy) y p) ∧
    (∀ u v, (modelAt h U.D.i ⟨U.D.i,F.mem _⟩).h u v =
      r.markedPairing b y (fromSheet r U b hx hy u) (fromSheet r U b hx hy v)) := by
  let q := read r U hx hy
  have eq : F.C.Z.proj q = U.D.atlas x := U.D.frame_proj r.comparison hx hy
  have hm : F.C.Z.proj q ∈ F.A U.D.i := eq.symm ▸ U.D.mem hx
  have es : sheet U.D.i F.C q (U.D.atlas x) = q := by
    rw [← eq]; exact sheet_self U.D.i F.C q hm
  have hs := on_sheet h U.D.i ⟨U.D.i,F.mem _⟩ F.C q (U.D.mem hx)
  dsimp only at hs
  rw [es] at hs
  have eg : h.frameGrading F.C (r.representative y) = h.frameGrading F.C q :=
    (r.at_sheet h U.D hx hy).1
  have ep : PureFrameGrading.form b F.C (r.representative y) = PureFrameGrading.form b F.C q :=
    (r.at_sheet h U.D hx hy).2
  unfold markedFil markedPairing effective PureFrameTate.pairing
  rw [eg,ep]
  exact hs

/-- The anchored vector read in a sheet does not depend on the lift. -/
theorem read_independent {z : r.V} (hx : x ∈ U.D.c.target) (hy : r.v y = x) (hz : r.v z = x)
    (v : E₀) :
    (fromSheet r U b hx hy).symm ((r.coord ⟨y,hy⟩).symm v) =
    (fromSheet r U b hx hz).symm ((r.coord ⟨z,hz⟩).symm v) := by
  have hd : retDeck F.C.Z (r.frameChange ⟨y,hy⟩ ⟨z,hz⟩) (read r U hx hy) = read r U hx hz :=
    r.frameChange_spec ⟨U.D.up x,U.D.base hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
  apply (fromSheet r U b hx hz).injective
  rw [LinearEquiv.apply_symm_apply]
  unfold fromSheet
  rw [← hd,PureFrameDescent.identify_deck,r.frameChange_complex,
    LinearEquiv.apply_symm_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

open scoped Classical in
def vector (b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V) (x : P.O.ratPt) (v : E₀) : chartSpace G b F.A F.q U.D.i :=
  if e : x ∈ U.D.c.target ∧ ∃ y, r.v y = x then
    (fromSheet r U b e.1 e.2.choose_spec).symm ((r.coord ⟨e.2.choose,e.2.choose_spec⟩).symm v)
  else 0

omit [FiniteDimensional ℂ B] in
theorem vector_eq (hx : x ∈ U.D.c.target) (hy : r.v y = x) (v : E₀) :
    vector r U b x v = toSheet r a U b hx hy ((r.markingToFibre a y).symm v) := by
  rw [vector,dite_eq_left (show x ∈ U.D.c.target ∧ ∃ y, r.v y = x from ⟨hx,y,hy⟩),
    read_independent r U hx _ hy,markingToFibre,r.coord_eq rfl hy,toSheet,
    LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply]

/-- Holomorphic in one local flat marking, only at the given point. -/
def FlatAt (φ : Cn n → P.O.ratPt) (v : Cn n → E₀) (t : Cn n) : Prop :=
  ∃ (W : Set (Cn n)) (τ : Cn n → r.V), W ∈ 𝓝 t ∧ ContinuousOn τ W ∧
    (∀ w ∈ W, r.v (τ w) = φ w) ∧ AnalyticAt ℂ (fun w ↦ (r.markingToFibre a (τ w)).symm (v w)) t

/-- In each actual chart the read frame is constant on a small ball. -/
theorem hol_vector {t : Cn n} {v : Cn n → E₀} (hφ : HolOn φ (sncBox A ρ))
    (ht : t ∈ sncBox A ρ) (hx : φ t ∈ U.D.c.target) (hv : FlatAt r a φ v t)
    (l : chartSpace G b F.A F.q U.D.i →ₗ[ℂ] ℂ) :
    HolAt (fun w ↦ l (vector r U b (φ w) (v w))) t := by
  obtain ⟨W,τ,hW,hτ,he,ha⟩ := hv
  have hn := (hφ ht).continuousAt.preimage_mem_nhds (U.D.c.open_target.mem_nhds hx)
  obtain ⟨ε,hε,hm⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (inter_mem
    ((sncBox_open A).mem_nhds ht) hn))
  let S := Metric.ball t ε
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp Metric.isPreconnected_ball
  have h0 : t ∈ S := Metric.mem_ball_self hε
  have hc : ContinuousOn φ S := fun _ hw ↦ (hφ (hm hw).2.1).continuousAt.continuousWithinAt
  have eq := U.D.readFrame_eq r.comparison (continuousOn_iff_continuous_domRestrict.mp hc)
    (fun w ↦ (hm w.property).2.2) (continuousOn_iff_continuous_domRestrict.mp
      (hτ.mono (show S ⊆ W from fun _ hw ↦ (hm hw).1))) (fun w ↦ he _ (hm w.property).1)
  let e := toSheet r a U b hx (he t (hm h0).1)
  apply holAt_of_analyticAt
  apply (((l.comp e.toLinearMap).toContinuousLinearMap.analyticAt _).comp ha).congr
  filter_upwards [Metric.ball_mem_nhds t hε] with w hw
  have e' : toSheet r a U b (hm hw).2.2 (he w (hm hw).1) = e := by
    have hf : Charts.readFrame F.C.F F.C.Z U.D.i (read r U (hm hw).2.2 (he w (hm hw).1)) =
        Charts.readFrame F.C.F F.C.Z U.D.i (read r U hx (he t (hm h0).1)) := eq ⟨w,hw⟩ ⟨t,h0⟩
    unfold e toSheet fromSheet identify PureFrameGrading.coord
    rw [hf]
  rw [vector_eq r a U (hm hw).2.2 (he w (hm hw).1),e']
  rfl

variable {d : ℤ → ℕ}

def coeff (x : P.O.ratPt) (v : ∀ p, Fin (d p) → E₀) : ℂ :=
  let C := U.D.flags h U.o.val
  coefficient C (col C (d := d) (fun p i ↦ vector r U b x (v p i)))

variable {r h a} (m : r.BoxMarking h a φ A ρ s) {t : Cn n}

theorem covers (ht : t ∈ sncBox A ρ) : r.v (m.σ (logBranch A t)) = φ t := by
  rw [m.proj _ (logBranch_mem ht), logProjection_branch ht]

theorem preserves (ht : t ∈ sncBox A ρ) (hx : φ t ∈ U.D.c.target) :
    let e := toSheet r a U b hx (covers m ht)
    Carries e (m.q (logBranch A t)) (U.D.flags h (φ t)) ∧
    ∀ u v, (modelAt h U.D.i ⟨U.D.i,F.mem _⟩).h (e u) (e v) = (r.markedModel h a m.u).h u v := by
  have hh := effective_sheet r h U hx (covers m ht)
  have hp : r.markedPairing b m.u = r.markedPairing b (m.σ (logBranch A t)) := by
    let : PreconnectedSpace (logBox A ρ) := isPreconnected_iff_preconnectedSpace.mp
      (logBox_convex A).isPreconnected
    rw [← m.base]
    exact ((r.markedPairing_flat h).comp_continuous
      (continuousOn_iff_continuous_domRestrict.mp m.cont)).apply_eq_of_preconnectedSpace
        ⟨_,logCenter_mem A m.hs m.hsρ⟩ ⟨_,logBranch_mem ht⟩
  dsimp only
  constructor
  · intro p v
    rw [hh.1 p,m.fil _ (logBranch_mem ht)]
    simp only [markedFil,Submodule.mem_comap,LinearEquiv.coe_coe,toSheet,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  · intro u v
    rw [hh.2,r.markedModel_form,hp]
    simp only [toSheet,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

/-- Compare all charts with one and the same moving basis. In particular no
chartwise bound, determinant, compatibility scalar, or lower bound is input. -/
theorem coeff_spec (ht : t ∈ sncBox A ρ) (hx : φ t ∈ U.domain h)
    (β : ∀ p, Basis (Fin (d p)) ℂ ((m.q (logBranch A t)).fil p))
    (w : ∀ p, Fin (d p) → ℂ) (v : ∀ p, Fin (d p) → E₀)
    (hv : ∀ p ∈ (r.markedModel h a m.u).steps, ∀ i, v p i =
      r.markingToFibre a (m.σ (logBranch A t)) (w p i • (β p i : B))) :
    ‖∏ p ∈ (r.markedModel h a m.u).steps, ∏ i, w p i‖ * wedgeLength β =
      ‖coeff r h U (φ t) v‖ * Real.sqrt (U.metric h (φ t)) := by
  have he := preserves U m ht (U.in_sheet h hx)
  refine chart_spec (Q := m.q (logBranch A t)) (C := U.D.flags h U.o.val)
    (R := U.D.flags h (φ t)) (d := d) (toSheet r a U b (U.in_sheet h hx) (covers m ht))
    rfl he.1 he.2 (U.in_graph h hx) β w (fun p i ↦ vector r U b (φ t) (v p i)) ?_
  intro p hp i
  rw [vector_eq r a U (U.in_sheet h hx) (covers m ht),hv p hp i,LinearEquiv.symm_apply_apply]

theorem coeff_change (K : F.GriffithsPatch P.wholeRefinement) (ht : t ∈ sncBox A ρ)
    (hx : φ t ∈ U.domain h) (hk : φ t ∈ K.domain h)
    (β : ∀ p, Basis (Fin (d p)) ℂ ((m.q (logBranch A t)).fil p))
    (w : ∀ p, Fin (d p) → ℂ) (v : ∀ p, Fin (d p) → E₀)
    (hv : ∀ p ∈ (r.markedModel h a m.u).steps, ∀ i, v p i =
      r.markingToFibre a (m.σ (logBranch A t)) (w p i • (β p i : B))) :
    coeff r h U (φ t) v * U.factor K h hx hk rfl = coeff r h K (φ t) v := by
  have he := (preserves U m ht (U.in_sheet h hx)).1
  have hr (p) : stepRank (U.D.flags h U.o.val) p = d p :=
    (he.centerRanks (m.q _).mem_hood (U.in_graph h hx) p).symm.trans
      ((finrank_eq_card_basis (β p)).trans (Fintype.card_fin _))
  have hs := U.ranks K h hx hk rfl
  unfold coeff factor
  apply coefficient_marked _ hs rfl (U.in_graph h hx)
  · intro p hp i
    rw [col,dite_eq_left (hr p),vector_eq r a U (U.in_sheet h hx) (covers m ht),
      hv p hp, LinearEquiv.symm_apply_apply]
    exact (he p _).mpr (Submodule.smul_mem _ _ (β p _).property)
  · intro p hp i
    rw [col,col,dite_eq_left (hr p),dite_eq_left ((hs p).symm.trans (hr p)),
      vector_eq r a U (U.in_sheet h hx) (covers m ht),
      vector_eq r a K (K.in_sheet h hk) (covers m ht),
      U.D.transition_frame b K.D r.comparison _ _ (covers m ht) (covers m ht)]
    simp only [toSheet,fromSheet,read,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    rfl
end BaseChart

namespace BoxMarking
open BaseChart
variable {r h a} (m : r.BoxMarking h a φ A ρ s)

/-- The scalar used on a column with real orders `α`, in principal coordinates.
Only the *weighted column in the local system* needs to be single-valued and
holomorphic. The principal power itself need not be holomorphic. -/
def twist (A : Finset (Fin n)) (α : Fin n → ℝ) (t : Cn n) : ℂ :=
  ∏ j ∈ A, t j ^ ((-α j : ℝ) : ℂ)

def monomial (A : Finset (Fin n)) (α : Fin n → ℝ) (t : Cn n) : ℝ :=
  ∏ j ∈ A, ‖t j‖ ^ α j

theorem monomial_pos {t : Cn n} (ht : t ∈ sncBox A ρ) (α : Fin n → ℝ) :
    0 < monomial A α t := Finset.prod_pos fun j hj ↦
  Real.rpow_pos_of_pos (norm_pos_iff.mpr ((ht j).2 hj)) _

theorem monomial_neg (A : Finset (Fin n)) (t : Cn n) (α : Fin n → ℝ) :
    monomial A (-α) t = (monomial A α t)⁻¹ := by
  simp only [monomial,Pi.neg_apply,Real.rpow_neg (norm_nonneg _),Finset.prod_inv_distrib]

theorem norm_twists {t : Cn n} (ht : t ∈ sncBox A ρ) {d : ℤ → ℕ}
    (S : Finset ℤ) (α : ∀ p, Fin (d p) → Fin n → ℝ) :
    ‖∏ p ∈ S, ∏ i, twist A (α p i) t‖ = monomial A (-(∑ p ∈ S, ∑ i, α p i)) t := by
  simp only [twist,norm_prod,Complex.norm_cpow_real]
  have hm (p : ℤ) : (∏ i, ∏ j ∈ A, ‖t j‖ ^ (-α p i j)) =
      ∏ j ∈ A, ∏ i, ‖t j‖ ^ (-α p i j) := Finset.prod_comm
  simp_rw [hm]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hpos := norm_pos_iff.mpr ((ht j).2 hj)
  simp only [Pi.neg_apply,Finset.sum_apply,← Finset.sum_neg_distrib,Real.rpow_sum_of_pos hpos]

local notation "𝓝₀" => 𝓝[sncBox A ρ] (0 : Cn n)

/-- Real orders are per column and per normal coordinate. The remaining
conditions concern only the ordinary vector space and the flat local system,
not a metric, a determinant, a transition factor or a power of a line. -/
def HasWeightedFrame : Prop :=
  ∃ (d : ℤ → ℕ) (g : Cn n → B ≃ₗ[ℂ] B) (u : Cn n → ∀ p, Fin (d p) → B)
      (α : ∀ p, Fin (d p) → Fin n → ℝ),
    Moderate A ρ g ∧
    (∀ p ∈ (r.markedModel h a m.u).steps, ∃ v : Fin (d p) → B, LinearIndependent ℂ v ∧
      ∀ i, Tendsto (fun t ↦ u t p i) 𝓝₀ (𝓝 (v i))) ∧
    ∀ᶠ t in 𝓝₀,
      (∃ β : ∀ p, Basis (Fin (d p)) ℂ ((m.q (logBranch A t)).fil p),
        ∀ p ∈ (r.markedModel h a m.u).steps, ∀ i, (β p i : B) = g t (u t p i)) ∧
      ∀ p ∈ (r.markedModel h a m.u).steps, ∀ i, FlatAt r a φ (fun z ↦ r.markingToFibre a (m.σ (logBranch A z))
        (twist A (α p i) z • g z (u z p i))) t

/-- The estimate on an honest punctured product. This is an intermediate
conclusion; it is never required of the filtration in `HasWeightedFrame`. -/
def ChartBound (h : PureFrameGrading.Compatible b G F.A F.q)
    (φ : Cn n → P.O.ratPt) (A : Finset (Fin n)) (ρ : ℝ) : Prop :=
  ∃ (c : 𝓘 → Cn n → ℂ) (α : Fin n → ℝ) (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∃ l : ℝ,
      (∀ I : 𝓘, φ t ∈ I.domain h → HolAt (c I) t ∧ c I t ≠ 0 ∧
        l = ‖c I t‖ * Real.sqrt (I.metric h (φ t))) ∧
      (∀ I K : 𝓘, ∀ (hi : φ t ∈ I.domain h) (hk : φ t ∈ K.domain h),
        c I t * I.factor K h hi hk rfl = c K t) ∧
      l ≤ C * (monomial A (-α) t * logs A t ^ k) ∧
      l⁻¹ ≤ C * (monomial A α t * logs A t ^ k)

private theorem weighted_bounds {t : Cn n} (ht : t ∈ sncBox A ρ) (α : Fin n → ℝ)
    {l C : ℝ} {k : ℕ} (hb : l ≤ C * logs A t ^ k ∧ l⁻¹ ≤ C * logs A t ^ k) :
    monomial A (-α) t * l ≤ C * (monomial A (-α) t * logs A t ^ k) ∧
    (monomial A (-α) t * l)⁻¹ ≤ C * (monomial A α t * logs A t ^ k) := by
  constructor
  · rw [mul_left_comm C]; exact mul_le_mul_of_nonneg_left hb.1 (monomial_pos ht _).le
  · rw [mul_inv,monomial_neg,inv_inv,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hb.2 (monomial_pos ht _).le

theorem chartBound_of_weighted (hφ : HolOn φ (sncBox A ρ)) (hf : m.HasWeightedFrame) :
    ChartBound h φ A ρ := by
  obtain ⟨d,g,u,α,hg,hu,hb⟩ := hf
  let v (t : Cn n) (p : ℤ) (i : Fin (d p)) := r.markingToFibre a (m.σ (logBranch A t))
    (twist A (α p i) t • g t (u t p i))
  let δ := ∑ p ∈ (r.markedModel h a m.u).steps, ∑ i, α p i
  obtain ⟨C,k,hC,hk⟩ := wedge_logs m.horiz m.hs m.hsρ hg (u := u) hu
  refine ⟨fun I t ↦ coeff r h I (φ t) (v t),δ,C,k,hC,?_⟩
  filter_upwards [hb,hk,self_mem_nhdsWithin] with t ht hbnd hx
  obtain ⟨β,hβ⟩ := ht.1
  let w := fun p i ↦ twist A (α p i) t
  have hw (p : ℤ) (hp : p ∈ (r.markedModel h a m.u).steps) (i : Fin (d p)) : v t p i =
      r.markingToFibre a (m.σ (logBranch A t)) (w p i • (β p i : B)) := by
    rw [hβ p hp i]
  refine ⟨monomial A (-δ) t * wedgeLength β,?_,?_,weighted_bounds hx δ (hbnd β hβ)⟩
  · intro I hi
    have he := coeff_spec I m hx hi β w (v t) hw
    rw [show ‖∏ p ∈ (r.markedModel h a m.u).steps, ∏ i, w p i‖ = monomial A (-δ) t from norm_twists hx _ α] at he
    refine ⟨?_,?_,he⟩
    · refine hol_col (C := I.D.flags h I.o.val) (d := d)
        (v := fun z p i ↦ vector r I b (φ z) (v z p i)) ?_
      intro p hp i l
      exact hol_vector r a I hφ hx (I.in_sheet h hi) (v := fun z ↦ v z p i) (ht.2 p hp i) l
    · intro hz
      rw [hz,norm_zero,zero_mul] at he
      exact (mul_pos (monomial_pos hx _) (wedgeLength_pos β)).ne' he
  · exact fun I K hi hk ↦ coeff_change I m K hx hi hk β w (v t) hw

/-- The unipotence test need only be made around actual normal components. -/
def UnipotentAxes : Prop := ∀ i ∈ A, IsNilpotent (m.transition i - 1)

theorem all_unipotent (hu : m.UnipotentAxes) (i : Fin n) : IsNilpotent (m.transition i - 1) := by
  by_cases hi : i ∈ A
  · exact hu i hi
  rw [transition,ite_eq_right hi,sub_self]; exact IsNilpotent.zero

variable (hu : ∀ i, IsNilpotent (m.transition i - 1))

/-- A local condition on the corrected filtration, not on the Griffiths line.
The germs are required only at the centre of the box. -/
def ExtendsFiltration : Prop :=
  ∃ (d : ℤ → ℕ) (u : Cn n → ∀ p, Fin (d p) → B),
    (∀ p ∈ (r.markedModel h a m.u).steps, LinearIndependent ℂ (u 0 p) ∧
      ∀ i, AnalyticAt ℂ (fun t ↦ u t p i) 0) ∧
    ∀ᶠ t in 𝓝₀, ∃ β : ∀ p, Basis (Fin (d p)) ℂ ((m.q (logBranch A t)).fil p),
      ∀ p ∈ (r.markedModel h a m.u).steps, ∀ i,
        (β p i : B) = gauge A hu (logBranch A t) (u t p i)

theorem flatAt_frame {v : Cn n → B} {t : Cn n} (ht : t ∈ sncBox A ρ)
    (hv : AnalyticAt ℂ v t) : FlatAt r a φ (fun w ↦ m.frame hu w (v w)) t := by
  let U := {w | w ∈ sncBox A ρ ∧ AnalyticAt ℂ (boxBranch A t) w}
  have hU : U ∈ 𝓝 t := inter_mem ((sncBox_open A).mem_nhds ht) (boxBranch_analytic ht).eventually_analyticAt
  have hb (w : Cn n) (hw : w ∈ U) : boxBranch A t w ∈ logBox A ρ := by
    rw [← preimage_sncBox (m.hs.trans m.hsρ),Set.mem_preimage,boxBranch_proj ht hw.1]; exact hw.1
  have hτ : ContinuousOn (m.σ ∘ boxBranch A t) U := m.cont.comp
    (fun _ hw ↦ hw.2.continuousAt.continuousWithinAt) hb
  have hc (w) (hw : w ∈ U) : r.v ((m.σ ∘ boxBranch A t) w) = φ w := by
    rw [Function.comp_apply,m.proj _ (hb w hw),boxBranch_proj ht hw.1]
  exact ⟨U,_,hU,hτ,hc,(m.frame_analytic hu ht hU hτ hc hv).1⟩

theorem weighted_of_extension (he : m.ExtendsFiltration hu) : m.HasWeightedFrame := by
  obtain ⟨d,u,hu',hb⟩ := he
  refine ⟨d,_,u,fun _ _ _ ↦ 0,moderate_gauge hu A ρ,?_,?_⟩
  · intro p hp
    exact ⟨u 0 p,(hu' p hp).1,fun i ↦
      ((hu' p hp).2 i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  have ha : ∀ᶠ t in 𝓝 (0 : Cn n), ∀ p ∈ (r.markedModel h a m.u).steps,
      ∀ i : Fin (d p), AnalyticAt ℂ (fun z ↦ u z p i) t :=
    (eventually_all_finset _).mpr fun p hp ↦ eventually_all.mpr fun i ↦
      ((hu' p hp).2 i).eventually_analyticAt
  filter_upwards [hb,ha.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ha' hx
  refine ⟨ht,fun p hp i ↦ ?_⟩
  simp only [twist,neg_zero,Complex.ofReal_zero,Complex.cpow_zero,Finset.prod_const_one,one_smul]
  exact m.flatAt_frame hu hx (ha' p hp i)

end BoxMarking

open BoxMarking

/-- One actual SNC coordinate germ at the given point of the base. The
boundary equation and its coordinates come from the fixed completion. -/
structure BaseBox {O : SchFT ℂ} (W : WindowCompletion O) (y : W.T.ratPt) where
  n : ℕ
  d : ℕ
  ρ : ℝ
  pos : 0 < ρ
  c : OAI.NumberTheory.Transcendence.Analytic.Chart (Cn (n+d)) W.T.ratPt
  w : Fin n → W.T.X.Raw
  φ : Cn (n+d) → O.ratPt
  eqn : Deng.Equation W.edge y
  source : interiorBox (n+d) ρ ⊆ c.source
  center : c 0 = y
  regular : ∀ i, W.T.X.RegAt y.val.support (w i)
  product : eqn.a = ∏ i, w i
  normal : ∀ t ∈ interiorBox (n+d) ρ, ∀ i, (c t).val.eval (w i) = t (i.castAdd d)
  off : ∀ t ∈ interiorBox (n+d) ρ, (c t).val.support ∉ W.edge ↔ t ∈ sncBox (normalAxes n d) ρ
  hol : HolOn φ (sncBox (normalAxes n d) ρ)
  lift : Set.EqOn (W.j.pt ∘ φ) c (sncBox (normalAxes n d) ρ)

namespace BaseBox
variable {O : SchFT ℂ} {W : WindowCompletion O} {y : W.T.ratPt}

theorem exists_box (W : WindowCompletion O) (y : W.T.ratPt) : Nonempty (BaseBox W y) := by
  classical
  let := Fintype.ofFinite (Scheme.Hom.active y.val.support W.tori.I)
  let ι := (Fintype.equivFin (Scheme.Hom.active y.val.support W.tori.I)).symm
  obtain ⟨d,ρ,hρ,c,w,φ,hc,h₀,hw,heq,hoff,hφ,hcφ⟩ :=
    exists_snc_plot W.j (W.tori.hs.sncAt _) W.tori.support ι
  obtain ⟨e,he,_⟩ := normal_equation W.tori.hs W.tori.support ι hw
  exact ⟨⟨_,d,ρ,hρ,c,w,φ,e,hc,h₀,fun i ↦ (hw i).1,he,heq,
    fun t ht ↦ Set.notMem_compl_iff.trans (hoff t ht),hφ,hcφ⟩⟩

variable (D : BaseBox W y)

abbrev axes := normalAxes D.n D.d

def coord (p : Off W.edge) := D.c.symm p.val

def normalCoord (p : W.T.ratPt) (i : Fin D.n) := p.val.eval (D.w i)

theorem hol_normal : HolAt D.normalCoord y :=
  regAt_pi.mpr fun i ↦ (D.regular i).holAt_eval.comp regAt_subtype_val

theorem equation (p : W.T.ratPt) : D.eqn.evalFn p = ∏ i, D.normalCoord p i := by
  change p.val.eval D.eqn.a = _
  rw [D.product,map_prod]; rfl

/-- The whole punctured filter is caught by this one product. In particular
there is no restriction on relative speeds of approach to different faces. -/
theorem inverse : Tendsto D.coord (punct W.edge y) (𝓝[sncBox D.axes D.ρ] 0) ∧
    ∀ᶠ p in punct W.edge y, HolAt D.coord p ∧ W.inside p = D.φ (D.coord p) ∧
      ∀ i, D.normalCoord p.val i = D.coord p (i.castAdd D.d) := by
  have h0 : 0 ∈ D.c.source := D.source (fun i ↦ by simpa using D.pos)
  have hy : y ∈ D.c.target := (congrArg (fun z ↦ z ∈ D.c.target) D.center).mp (D.c.map_source h0)
  have hz : D.c.symm y = 0 := (congrArg D.c.symm D.center.symm).trans (D.c.left_inv h0)
  have ht : Tendsto D.coord (punct W.edge y) (𝓝 0) := by
    rw [← hz]
    exact (D.c.symm_regAt hy).continuousAt.tendsto.comp (punct_nhds _ _)
  have hU : interiorBox (D.n+D.d) D.ρ ∈ 𝓝 (0 : Cn (D.n+D.d)) :=
    open_interiorBox.mem_nhds (fun _ ↦ by simpa using D.pos)
  have hh : ∀ᶠ p in punct W.edge y, p.val ∈ D.c.target ∧ D.c (D.coord p) = p.val ∧
      D.coord p ∈ sncBox D.axes D.ρ := by
    filter_upwards [(punct_nhds W.edge y) (D.c.open_target.mem_nhds hy),ht hU] with p hp hq
    have hr : D.c (D.coord p) = p.val := D.c.right_inv hp
    exact ⟨hp,hr,(D.off _ hq).mp (by rw [hr]; exact p.property)⟩
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨ht,hh.mono fun _ hp ↦ hp.2.2⟩,?_⟩
  filter_upwards [hh] with p hp
  refine ⟨(D.c.symm_regAt hp.1).comp regAt_subtype_val,?_,fun i ↦ ?_⟩
  · exact (W.j.isOpenEmbedding_pt _).injective ((W.inside_eq p).trans ((D.lift hp.2.2).trans hp.2.1).symm)
  · exact (congrArg (fun q : W.T.ratPt ↦ q.val.eval (D.w i)) hp.2.1.symm).trans
      (D.normal _ (fun j ↦ (hp.2.2 j).1) i)

theorem size {p : Off W.edge} (hp : ∀ i, D.normalCoord p.val i = D.coord p (i.castAdd D.d))
    (α : Fin (D.n+D.d) → ℝ) (k : ℕ) :
    logFrameSize (fun i ↦ α (i.castAdd D.d)) (fun _ ↦ (k : ℝ)) (D.normalCoord p.val) =
      monomial D.axes α (D.coord p) * logs D.axes (D.coord p) ^ k := by
  simp only [logFrameSize,hp,Real.rpow_natCast,Finset.prod_mul_distrib,Finset.prod_pow,
    monomial,logs,axes,prod_normalAxes]
end BaseBox

variable (W : WindowCompletion P.O)

/-- Return from a product to the *original* base, using the anchor only to
name the common length. Neither the anchor nor the chosen branches need be
continuous. -/
theorem baseEstimate_of_chartBound
    (H : ∀ y : W.T.ratPt, y.val.support ∈ W.edge →
      ∃ D : BaseBox W y, ChartBound h D.φ D.axes D.ρ) : BaseEstimate h W := by
  intro y hy
  obtain ⟨D,c,α,C,k,hC,hc⟩ := H y hy
  let T := baseCocycle h W
  let c' := fun (I : 𝓘) (p : Off W.edge) ↦ c I (D.coord p)
  let l' := fun p ↦ ‖c' (T.anchor p) p‖ * Real.sqrt (baseMetric h W (T.anchor p) p)
  refine ⟨D.eqn,D.n,D.normalCoord,c',l',fun i ↦ α (i.castAdd D.d),fun _ ↦ k,fun _ ↦ k,
    C,C,D.hol_normal,D.equation,hC,hC,?_⟩
  filter_upwards [D.inverse.1.eventually hc,D.inverse.2] with p hp hv
  obtain ⟨l,hi,hk,hl,hl'⟩ := hp
  have hs (I : 𝓘) (hi' : p ∈ T.domain I) : D.φ (D.coord p) ∈ I.domain h := by
    rw [← hv.2.1]; exact hi'
  have he (I : 𝓘) (hi' : p ∈ T.domain I) : l = ‖c' I p‖ * Real.sqrt (baseMetric h W I p) := by
    change l = ‖c I (D.coord p)‖ * Real.sqrt (I.metric h (W.inside p))
    rw [hv.2.1]; exact (hi I (hs I hi')).2.2
  have hL : l' p = l := (he (T.anchor p) (T.mem_anchor p)).symm
  refine ⟨?_,?_,?_,?_⟩
  · intro I hm
    have hI := hi I (hs I hm)
    exact ⟨hI.1.comp hv.1,hI.2.1,hL.trans (he I hm)⟩
  · intro I K hI hK
    change c I (D.coord p) * baseFactor h W I K p = c K (D.coord p)
    rw [baseFactor_eq h W I K hI hK]
    have htr (x : P.O.ratPt) (e : W.inside p = x) (h₁ : x ∈ I.domain h) (h₂ : x ∈ K.domain h) :
        I.factor K h hI hK rfl = I.factor K h h₁ h₂ rfl := by subst x; rfl
    rw [htr _ hv.2.1 (hs I hI) (hs K hK)]
    exact hk I K _ _
  · rw [hL]
    rw [← D.size hv.2.2 (-α) k] at hl
    exact hl
  · rw [hL, D.size hv.2.2 α k]; exact hl'

/-- A single marking of a single base chart per boundary point suffices.
All normal powers, including their signs, are computed from the columns. -/
theorem baseEstimate_of_weightedFrames
    (H : ∀ y : W.T.ratPt, y.val.support ∈ W.edge →
      ∃ (D : BaseBox W y) (s : ℝ) (m : r.BoxMarking h a D.φ D.axes D.ρ s),
        m.HasWeightedFrame) : BaseEstimate h W := by
  apply baseEstimate_of_chartBound h W
  intro y hy
  obtain ⟨D,s,m,hf⟩ := H y hy
  exact ⟨D,m.chartBound_of_weighted D.hol hf⟩

theorem baseEstimate_of_unipotentFrames
    (H : ∀ y : W.T.ratPt, y.val.support ∈ W.edge →
      ∃ (D : BaseBox W y) (s : ℝ) (m : r.BoxMarking h a D.φ D.axes D.ρ s)
        (hu : m.UnipotentAxes), m.ExtendsFiltration (m.all_unipotent hu)) : BaseEstimate h W := by
  apply r.baseEstimate_of_weightedFrames h a W
  intro y hy
  obtain ⟨D,s,m,hu,he⟩ := H y hy
  exact ⟨D,s,m,m.weighted_of_extension _ he⟩

namespace BoxMarking
variable {r h a} (m : r.BoxMarking h a φ A ρ s)

/-- Fixed intrinsic ranks; they are not an extra assumption on the box. -/
def rankAtCenter (p : ℤ) := stepRank (m.q (logCenter A s)) p

theorem rank_eq {t : Cn n} (ht : t ∈ sncBox A ρ) (p : ℤ) :
    stepRank (m.q (logBranch A t)) p = m.rankAtCenter p := by
  let X := logBox A ρ
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp (logBox_convex A).isPreconnected
  have hc : IsLocallyConstant (fun z : X ↦ stepRank (m.q z.val) p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    have hh : HolAt m.q z.val := flag_horizontal_hol (((logBox_open A).eventually_mem z.property).mono m.horiz)
    have ht' : ContinuousAt (fun t : X ↦ m.q t.val) z := hh.continuousAt.comp continuousAt_subtype_val
    filter_upwards [ht'.eventually (m.q z.val).hood_mem_nhds] with w hw
    exact stepRank_eq hw p
  exact hc.apply_eq_of_preconnectedSpace ⟨_,logBranch_mem ht⟩ ⟨_,logCenter_mem A m.hs m.hsρ⟩

/-- Convergence to independent families and pointwise inclusion suffice;
there is no spanning test on a punctured neighbourhood, even for zero ranks. -/
theorem bases_of_limits {g : Cn n → B ≃ₗ[ℂ] B}
    {u : Cn n → ∀ p, Fin (m.rankAtCenter p) → B}
    (hv : ∀ p ∈ (r.markedModel h a m.u).steps,
      ∃ v : Fin (m.rankAtCenter p) → B, LinearIndependent ℂ v ∧
        ∀ i, Tendsto (fun t ↦ u t p i) (𝓝[sncBox A ρ] 0) (𝓝 (v i)))
    (hm : ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∀ p ∈ (r.markedModel h a m.u).steps,
      ∀ i, g t (u t p i) ∈ (m.q (logBranch A t)).fil p) :
    ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n),
      ∃ β : ∀ p, Basis (Fin (m.rankAtCenter p)) ℂ ((m.q (logBranch A t)).fil p),
        ∀ p ∈ (r.markedModel h a m.u).steps, ∀ i, (β p i : B) = g t (u t p i) := by
  classical
  let : CompleteSpace B := FiniteDimensional.complete ℂ B
  have hl : ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n), ∀ p ∈ (r.markedModel h a m.u).steps,
      LinearIndependent ℂ (u t p) := by
    apply (eventually_all_finset _).mpr
    intro p hp
    obtain ⟨v,hv',ht⟩ := hv p hp
    exact (show Tendsto (fun t ↦ u t p) (𝓝[sncBox A ρ] 0) (𝓝 v) from tendsto_pi_nhds.mpr ht).eventually
      hv'.eventually
  filter_upwards [hl,hm,self_mem_nhdsWithin] with t ht hmem hx
  have hb (p : ℤ) : ∃ β : Basis (Fin (m.rankAtCenter p)) ℂ ((m.q (logBranch A t)).fil p),
      p ∈ (r.markedModel h a m.u).steps → ∀ i, (β i : B) = g t (u t p i) := by
    let E := (m.q (logBranch A t)).fil p
    have hr : finrank ℂ E = m.rankAtCenter p := m.rank_eq hx p
    by_cases hp : p ∈ (r.markedModel h a m.u).steps
    · let v : Fin (m.rankAtCenter p) → E := fun i ↦ ⟨_,hmem p hp i⟩
      have hi : LinearIndependent ℂ v := LinearIndependent.of_comp E.subtype
        ((ht p hp).map' (g t).toLinearMap (g t).ker)
      have hs : Submodule.span ℂ (Set.range v) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hi).trans ((Fintype.card_fin _).trans hr.symm))
      exact ⟨Basis.mk hi hs.ge,fun _ i ↦ by rw [Basis.mk_apply]⟩
    exact ⟨(finBasis ℂ E).reindex (finCongr hr),fun h' ↦ (hp h').elim⟩
  choose β hβ using hb
  exact ⟨β,hβ⟩

/-- An analytic germ need only land in the corrected step. The independence
condition is checked at the centre, not throughout a varying flag chart. -/
def HasGerms (hu : ∀ i, IsNilpotent (m.transition i - 1)) : Prop :=
  ∃ u : Cn n → ∀ p, Fin (m.rankAtCenter p) → B,
    ∀ p ∈ (r.markedModel h a m.u).steps, LinearIndependent ℂ (u 0 p) ∧ ∀ i,
      AnalyticAt ℂ (fun t ↦ u t p i) 0 ∧ ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n),
        gauge A hu (logBranch A t) (u t p i) ∈ (m.q (logBranch A t)).fil p

theorem extension_of_germs {hu : ∀ i, IsNilpotent (m.transition i - 1)} (hg : m.HasGerms hu) :
    m.ExtendsFiltration hu := by
  obtain ⟨u,hu'⟩ := hg
  refine ⟨m.rankAtCenter,u,fun p hp ↦ ⟨(hu' p hp).1,fun i ↦ ((hu' p hp).2 i).1⟩,?_⟩
  refine m.bases_of_limits (g := fun t ↦ gauge A hu (logBranch A t)) (u := u) ?_ ?_
  · exact fun p hp ↦ ⟨u 0 p,(hu' p hp).1,fun i ↦
      ((hu' p hp).2 i).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  · exact (eventually_all_finset _).mpr fun p hp ↦ eventually_all.mpr fun i ↦ ((hu' p hp).2 i).2
end BoxMarking

/-- The SNC coordinates and flat marking can always be chosen on the base.
This version exposes only the two tests on those actual charts. -/
theorem baseEstimate_of_unipotentGerms
    (H : ∀ (y : W.T.ratPt), y.val.support ∈ W.edge → ∀ (D : BaseBox W y)
      (m : r.BoxMarking h a D.φ D.axes D.ρ (D.ρ/2)),
      ∃ hu : m.UnipotentAxes, m.HasGerms (m.all_unipotent hu)) : BaseEstimate h W := by
  apply r.baseEstimate_of_unipotentFrames h a W
  intro y hy
  obtain ⟨D⟩ := BaseBox.exists_box W y
  obtain ⟨m⟩ := r.boxMarking_nonempty h a D.hol (half_pos D.pos) (half_lt_self D.pos)
  obtain ⟨hu,hg⟩ := H y hy D m
  exact ⟨D,_,m,hu,m.extension_of_germs hg⟩

/-! ## A criterion without filtration frames

Fixed transverse linear forms normalize the determinants. Their choice only
uses the accumulation directions of subspaces in a fixed complex vector space.
The inverse ambient frame, not the principal logarithm, is read analytically.
-/
namespace BoxMarking
open BaseChart Higgs.Plucker.Transverse
variable {r h a} (m : r.BoxMarking h a φ A ρ s) (g : Cn n → B ≃ₗ[ℂ] B)
    (rows : ℤ → ℕ → B →ₗ[ℂ] ℂ) (I : F.GriffithsPatch P.wholeRefinement) {t : Cn n}

open scoped Classical in
/-- From the sheet to corrected coordinates. Off the sheet choose any
identification: the chosen value is never used in a comparison or a germ. -/
def readBack (t : Cn n) : chartSpace G b F.A F.q I.D.i ≃ₗ[ℂ] B :=
  if h' : t ∈ sncBox A ρ ∧ φ t ∈ I.D.c.target then
    (toSheet r a I b h'.2 (covers m h'.1)).symm.trans (g t).symm
  else (identify I.D.i F.C b (r.representative m.u)).trans a.symm

theorem readBack_eq (ht : t ∈ sncBox A ρ) (hi : φ t ∈ I.D.c.target) :
    m.readBack g I t = (toSheet r a I b hi (covers m ht)).symm.trans (g t).symm := by
  rw [readBack,dite_eq_left (And.intro ht hi)]

/-- Only constant vectors in one flat local lift need to be tested. -/
def AnalyticRead : Prop := ∀ t ∈ sncBox A ρ,
  ∃ (W : Set (Cn n)) (τ : Cn n → r.V), W ∈ 𝓝 t ∧ ContinuousOn τ W ∧
    (∀ w ∈ W, r.v (τ w) = φ w) ∧ ∀ v : B, AnalyticAt ℂ (fun w ↦ (g w).symm
      ((r.markingToFibre a (m.σ (logBranch A w))).symm (r.markingToFibre a (τ w) v))) t

theorem hol_readBack (hφ : HolOn φ (sncBox A ρ)) (ha : m.AnalyticRead g)
    (ht : t ∈ sncBox A ρ) (hi : φ t ∈ I.D.c.target)
    (v : chartSpace G b F.A F.q I.D.i) (l : B →ₗ[ℂ] ℂ) :
    HolAt (fun w ↦ l (m.readBack g I w v)) t := by
  obtain ⟨W,τ,hW,hτ,he,ha'⟩ := ha t ht
  have hn := (hφ ht).continuousAt.preimage_mem_nhds (I.D.c.open_target.mem_nhds hi)
  obtain ⟨ε,hε,hm⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (inter_mem
    ((sncBox_open A).mem_nhds ht) hn))
  let S := Metric.ball t ε
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp Metric.isPreconnected_ball
  have h0 : t ∈ S := Metric.mem_ball_self hε
  have hc : ContinuousOn φ S := fun _ hw ↦ (hφ (hm hw).2.1).continuousAt.continuousWithinAt
  have eq := I.D.readFrame_eq r.comparison (continuousOn_iff_continuous_domRestrict.mp hc)
    (fun w ↦ (hm w.property).2.2) (continuousOn_iff_continuous_domRestrict.mp
      (hτ.mono (show S ⊆ W from fun _ hw ↦ (hm hw).1))) (fun w ↦ he _ (hm w.property).1)
  let e := toSheet r a I b hi (he t (hm h0).1)
  apply holAt_of_analyticAt
  apply ((l.toContinuousLinearMap.analyticAt _).comp (ha' (e.symm v))).congr
  filter_upwards [Metric.ball_mem_nhds t hε] with w hw
  have e' : toSheet r a I b (hm hw).2.2 (he w (hm hw).1) = e := by
    have hf : Charts.readFrame F.C.F F.C.Z I.D.i (read r I (hm hw).2.2 (he w (hm hw).1)) =
        Charts.readFrame F.C.F F.C.Z I.D.i (read r I hi (he t (hm h0).1)) := eq ⟨w,hw⟩ ⟨t,h0⟩
    unfold e toSheet fromSheet identify PureFrameGrading.coord
    rw [hf]
  let x := r.markingToFibre a (τ w) (e.symm v)
  have hv := (vector_eq (b := b) r a I (hm hw).2.2 (covers m (hm hw).2.1) x).symm.trans
    (vector_eq (b := b) r a I (hm hw).2.2 (he w (hm hw).1) x)
  rw [e',show x = r.markingToFibre a (τ w) (e.symm v) from rfl,
    LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply] at hv
  have hv' := congrArg (toSheet r a I b (hm hw).2.2 (covers m (hm hw).2.1)).symm hv
  rw [LinearEquiv.symm_apply_apply] at hv'
  rw [m.readBack_eq g I (hm hw).2.1 (hm hw).2.2,LinearEquiv.trans_apply]
  exact congrArg (fun u ↦ l ((g w).symm u)) hv'

def pivot (t : Cn n) : ℂ := Transverse.scalar rows (I.D.flags h I.o.val) (I.D.flags h (φ t))
  (m.readBack g I t)

theorem pivot_change (K : F.GriffithsPatch P.wholeRefinement) (ht : t ∈ sncBox A ρ)
    (hi : φ t ∈ I.domain h) (hk : φ t ∈ K.domain h) :
    m.pivot g rows I t * I.factor K h hi hk rfl = m.pivot g rows K t := by
  unfold pivot factor
  apply scalar_marked rows _ (I.ranks K h hi hk rfl) rfl (I.carries K h hi hk rfl)
    (I.in_graph h hi) (K.in_graph h hk)
  intro v
  rw [m.readBack_eq g I ht (I.in_sheet h hi),m.readBack_eq g K ht (K.in_sheet h hk),
    I.D.transition_frame b K.D r.comparison _ _ (covers m ht) (covers m ht)]
  simp only [toSheet,fromSheet,BaseChart.read,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
    LinearEquiv.apply_symm_apply,LinearEquiv.symm_symm]

theorem pivot_spec (hφ : HolOn φ (sncBox A ρ)) (ha : m.AnalyticRead g)
    (ht : t ∈ sncBox A ρ) (hi : φ t ∈ I.domain h)
    (hne : Transverse.scalar rows (m.q (logBranch A t)) (m.q (logBranch A t)) (g t).symm ≠ 0) :
    HolAt (m.pivot g rows I) t ∧ m.pivot g rows I t ≠ 0 ∧
    Transverse.length rows (m.q (logBranch A t)) (m.q (logBranch A t)) (g t).symm =
      ‖m.pivot g rows I t‖ * Real.sqrt (I.metric h (φ t)) := by
  have he := preserves I m ht (I.in_sheet h hi)
  have hr := he.1.centerRanks (m.q _).mem_hood (I.in_graph h hi)
  have hs := scalar_marked rows (toSheet r a I b (I.in_sheet h hi) (covers m ht)) hr rfl he.1
    (m.q _).mem_hood (I.in_graph h hi) (g := (g t).symm) (k := m.readBack g I t) (by
      intro v
      rw [m.readBack_eq g I ht (I.in_sheet h hi),LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply])
  have hn : m.pivot g rows I t ≠ 0 := by
    rw [pivot,← hs]
    exact mul_ne_zero hne (markedDet_ne hr he.1 (m.q _).mem_hood (I.in_graph h hi))
  refine ⟨hol_scalar rows (q := fun w ↦ I.D.flags h (φ w)) (g := m.readBack g I)
    ((I.D.hol_flags h (I.in_sheet h hi)).comp (hφ ht)) (I.in_graph h hi)
    (m.hol_readBack g I hφ ha ht (I.in_sheet h hi)) hn,hn,?_⟩
  unfold Transverse.length pivot metric
  rw [← hs,norm_mul,pluckerMetric_marked hr rfl he.1 he.2 (I.in_graph h hi),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),mul_assoc]

/-- A fixed readout in a single marking descends to *all* the actual sheets. -/
theorem chartBound_of_pivot (hφ : HolOn φ (sncBox A ρ)) (ha : m.AnalyticRead g)
    {α : Fin n → ℝ} {C : ℝ} {k : ℕ} (hC : 0 < C)
    (hb : ∀ᶠ t in 𝓝[sncBox A ρ] (0 : Cn n),
      let Q := m.q (logBranch A t)
      let l := Transverse.length rows Q Q (g t).symm
      Transverse.scalar rows Q Q (g t).symm ≠ 0 ∧
        l ≤ C * (monomial A (-α) t * logs A t ^ k) ∧
        l⁻¹ ≤ C * (monomial A α t * logs A t ^ k)) : ChartBound h φ A ρ := by
  refine ⟨m.pivot g rows,α,C,k,hC,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with t ht hx
  exact ⟨_,fun I hi ↦ m.pivot_spec g rows I hφ ha hx hi ht.1,
    fun I K hi hk ↦ m.pivot_change g rows I K hx hi hk,ht.2⟩

/-- The span of all limiting vectors of each corrected step has dimension
at most its intrinsic rank. This makes no reference to bases or analyticity. -/
def LimitRank : Prop :=
  ∀ p ∈ (r.markedModel h a m.u).steps,
    finrank ℂ (limitSpan (𝓝[sncBox A ρ] (0 : Cn n)) (fun t ↦
      ((m.q (logBranch A t)).fil p).map (g t).symm.toLinearMap)) ≤ m.rankAtCenter p

theorem chartBound_of_limitRank (hφ : HolOn φ (sncBox A ρ)) (ha : m.AnalyticRead g)
    (hg : Moderate A ρ g) (hr : m.LimitRank g) : ChartBound h φ A ρ := by
  let q := fun t ↦ m.q (logBranch A t)
  obtain ⟨D,k,hD,hd⟩ := hodge_logs m.horiz m.hs m.hsρ hg
  obtain ⟨u,C,hC,hb⟩ := exists_scalar_growth (q := q) (g := fun t ↦ (g t).symm)
    (r := m.rankAtCenter) (K := fun t ↦ D * logs A t ^ k) (by
      filter_upwards [self_mem_nhdsWithin] with t ht p _
      exact m.rank_eq ht p) (by
      filter_upwards [hd] with t ht
      refine ⟨mul_nonneg hD.le (pow_nonneg (zero_le_one.trans (one_le_logs A t)) _),fun v ↦ ?_⟩
      simpa only [LinearEquiv.apply_symm_apply] using ht ((g t).symm v)) hr
  let N := ∑ p ∈ (r.markedModel h a m.u).steps, m.rankAtCenter p
  apply m.chartBound_of_pivot g u hφ ha (α := 0) (k := k*N) (mul_pos hC (pow_pos hD N))
  filter_upwards [hb] with t ht
  dsimp only
  simp only [neg_zero,monomial,Pi.zero_apply,Real.rpow_zero,Finset.prod_const_one,one_mul]
  rw [pow_mul,mul_assoc,← mul_pow]
  exact ht (q t) (q t).mem_hood

theorem analyticRead_gauge (hu : ∀ i, IsNilpotent (m.transition i - 1)) :
    m.AnalyticRead (fun t ↦ gauge A hu (logBranch A t)) := by
  intro t ht
  obtain ⟨W,τ,hW,hτ,he,_⟩ := m.flatAt_frame hu ht (analyticAt_const (v := (0 : B)))
  exact ⟨W,τ,hW,hτ,he,fun v ↦ (m.frame_analytic hu ht hW hτ he (analyticAt_const (v := v))).2⟩

end BoxMarking

/-- One marked SNC box per boundary point. No analytic extension, positivity
of a limiting flag, or choice of filtration frames is required. -/
theorem baseEstimate_of_unipotentLimitRank
    (H : ∀ y : W.T.ratPt, y.val.support ∈ W.edge →
      ∃ (D : BaseBox W y) (s : ℝ) (m : r.BoxMarking h a D.φ D.axes D.ρ s)
        (hu : m.UnipotentAxes), m.LimitRank (fun t ↦
          gauge D.axes (m.all_unipotent hu) (logBranch D.axes t))) : BaseEstimate h W := by
  apply baseEstimate_of_chartBound h W
  intro y hy
  obtain ⟨D,s,m,hu,hr⟩ := H y hy
  exact ⟨D,m.chartBound_of_limitRank _ D.hol (m.analyticRead_gauge (m.all_unipotent hu))
    (moderate_gauge _ _ _) hr⟩

end SelectedFrame.Restriction
end Positive.Active
end

/-! ## Independent axiom audit for the base estimates -/
#print axioms Positive.Active.Higgs.Plucker.BaseGauge.gaugeBound_logs
#print axioms Positive.Active.Higgs.Plucker.BaseGauge.wedge_logs
#print axioms Positive.Active.SelectedFrame.Restriction.BaseChart.coeff_change
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.weighted_of_extension
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.extension_of_germs
#print axioms Positive.Active.SelectedFrame.Restriction.baseEstimate_of_chartBound
#print axioms Positive.Active.SelectedFrame.Restriction.baseEstimate_of_weightedFrames
#print axioms Positive.Active.SelectedFrame.Restriction.baseEstimate_of_unipotentFrames
#print axioms Positive.Active.SelectedFrame.Restriction.baseEstimate_of_unipotentGerms
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.pivot_spec
#print axioms Positive.Active.SelectedFrame.Restriction.BoxMarking.chartBound_of_limitRank
#print axioms Positive.Active.SelectedFrame.Restriction.baseEstimate_of_unipotentLimitRank
