import Q476.AlgoZariski
import Q476.AlgoNormalize

/-! Zariski continuity on the nonvanishing domain of a homogeneous chart.
Different charts need agree with the prescribed map only on the given set. -/

namespace Q476.Algo

open scoped Q476.Algo.Zariski
open MvPolynomial

variable {K : Type*} [Field K] {d : ℕ}

def chartDomain (chart : Fin d → PolyExpr (Fin d) K) : Set (NormalPoint K d) :=
  {x | chartValue chart x.val ≠ 0}

def atlasDomain (charts : List (Fin d → PolyExpr (Fin d) K)) : Set (NormalPoint K d) :=
  {x | ∃ chart ∈ charts, chartValue chart x.val ≠ 0}

theorem isOpen_chartDomain (chart : Fin d → PolyExpr (Fin d) K)
    (hom : ∃ m : ℕ, ∀ j, (chart j).toMv.IsHomogeneous m) :
    IsOpen (chartDomain chart) := by
  obtain ⟨m, hm⟩ := hom
  have eq : chartDomain chart =
      ⋃ j, {x : NormalPoint K d | eval x.val (chart j).toMv ≠ 0} := by
    ext x
    simp [chartDomain, Function.ne_iff, chartValue, PolyExpr.value_eq_eval]
  rw [eq]
  exact isOpen_iUnion fun j => isOpen_homogeneous_ne (hm j)

theorem isOpen_atlasDomain (charts : List (Fin d → PolyExpr (Fin d) K))
    (hom : ∀ chart ∈ charts, ∃ m : ℕ, ∀ j, (chart j).toMv.IsHomogeneous m) :
    IsOpen (atlasDomain charts) := by
  have eq : atlasDomain charts = ⋃ chart ∈ charts, chartDomain chart := by
    ext x
    simp [atlasDomain, chartDomain]
  rw [eq]
  exact isOpen_iUnion fun chart => isOpen_iUnion fun hc => isOpen_chartDomain chart (hom chart hc)

/-- Pulling back a degree n equation along a degree m chart gives a
homogeneous equation of degree m*n, including when the equation vanishes. -/
theorem chart_substitute (chart : Fin d → PolyExpr (Fin d) K)
    {m : ℕ} (hom : ∀ j, (chart j).toMv.IsHomogeneous m)
    {p : MvPolynomial (Fin d) K} {n : ℕ} (hp : p.IsHomogeneous n) :
    ∃ q : MvPolynomial (Fin d) K, q.IsHomogeneous (m * n) ∧
      ∀ x : Fin d → K, eval x q = eval (chartValue chart x) p := by
  refine ⟨eval₂ C (fun j => (chart j).toMv) p,
    hp.eval₂ C _ (fun r => isHomogeneous_C _ r) hom, ?_⟩
  intro x
  have comp : (eval x).comp (C : K →+* MvPolynomial (Fin d) K) = RingHom.id K :=
    RingHom.ext fun r => eval_C r
  have values : (fun j => eval x (chart j).toMv) = chartValue chart x :=
    funext fun j => (PolyExpr.value_eq_eval (chart j) x).symm
  rw [eval_eval₂, comp, eval₂_id, values]

theorem isOpen_chart_pullback (chart : Fin d → PolyExpr (Fin d) K)
    (hom : ∃ m : ℕ, ∀ j, (chart j).toMv.IsHomogeneous m)
    {p : MvPolynomial (Fin d) K} {n : ℕ} (hp : p.IsHomogeneous n) :
    IsOpen {x : NormalPoint K d | eval (chartValue chart x.val) p ≠ 0} := by
  obtain ⟨_, hm⟩ := hom
  obtain ⟨q, hq, eq⟩ := chart_substitute chart hm hp
  have sets : {x : NormalPoint K d | eval (chartValue chart x.val) p ≠ 0} =
      {x : NormalPoint K d | eval x.val q ≠ 0} := by
    ext x
    simp only [Set.mem_setOf_eq, eq]
  rw [sets]
  exact isOpen_homogeneous_ne hq

variable [DecidableEq K]

theorem eval_decode_ne_zero_iff (v : {w : Fin d → K // w ≠ 0})
    {p : MvPolynomial (Fin d) K} {n : ℕ} (hp : p.IsHomogeneous n) :
    eval (decode v).val p ≠ 0 ↔ eval v.val p ≠ 0 := by
  have scale : (decode v).val = (v.val (pivot v))⁻¹ • v.val := by
    funext j
    change v.val j / v.val (pivot v) = (v.val (pivot v))⁻¹ * v.val j
    rw [div_eq_mul_inv, mul_comm]
  rw [scale, hp.eval_smul]
  exact ⟨fun h => right_ne_zero_of_mul h, mul_ne_zero (pow_ne_zero n (inv_ne_zero (pivot_ne_zero v)))⟩

theorem continuousOn_chartDomain (chart : Fin d → PolyExpr (Fin d) K)
    (hom : ∃ m : ℕ, ∀ j, (chart j).toMv.IsHomogeneous m)
    (f : NormalPoint K d → NormalPoint K d)
    (agree : ∀ x : NormalPoint K d, ∀ h : chartValue chart x.val ≠ 0,
      f x = decode ⟨chartValue chart x.val, h⟩) :
    ContinuousOn f (chartDomain chart) := by
  apply continuousOn_normalZariski
  intro p n hp
  refine ⟨_, isOpen_chart_pullback chart hom hp, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  apply and_congr_right
  intro hx
  rw [agree x hx]
  exact (eval_decode_ne_zero_iff ⟨chartValue chart x.val, hx⟩ hp).symm

theorem continuousOn_atlasDomain (surface : Set (NormalPoint K d))
    (charts : List (Fin d → PolyExpr (Fin d) K))
    (hom : ∀ chart ∈ charts, ∃ m : ℕ, ∀ j, (chart j).toMv.IsHomogeneous m)
    (f : NormalPoint K d → NormalPoint K d)
    (agree : ∀ chart ∈ charts, ∀ x ∈ surface, ∀ h : chartValue chart x.val ≠ 0,
      f x = decode ⟨chartValue chart x.val, h⟩) :
    ContinuousOn f (surface ∩ atlasDomain charts) := by
  apply continuousOn_normalZariski
  intro p n hp
  refine ⟨⋃ chart ∈ charts, chartDomain chart ∩
    {x : NormalPoint K d | eval (chartValue chart x.val) p ≠ 0}, ?_, ?_⟩
  · exact isOpen_iUnion fun chart => isOpen_iUnion fun hc =>
      (isOpen_chartDomain chart (hom chart hc)).inter (isOpen_chart_pullback chart (hom chart hc) hp)
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx, chart, hc, hdom, hval⟩
      refine ⟨hx, ?_⟩
      rw [agree chart hc x hx.1 hdom]
      exact (eval_decode_ne_zero_iff ⟨chartValue chart x.val, hdom⟩ hp).mpr hval
    · rintro ⟨hx, hval⟩
      obtain ⟨chart, hc, hdom⟩ := hx.2
      refine ⟨hx, chart, hc, hdom, ?_⟩
      rw [agree chart hc x hx.1 hdom] at hval
      exact (eval_decode_ne_zero_iff ⟨chartValue chart x.val, hdom⟩ hp).mp hval

end Q476.Algo
