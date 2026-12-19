import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Zero-weight growth for pullbacks in Deng (2.4) and (6.3)

Only a power divisibility in the opposite direction to the ramification
estimate is required. This weaker form applies to every local boundary
equation, even at intersections of arbitrary multiplicity. -/
noncomputable section
open Filter Topology
namespace Positive.Active.Deng
variable {X Y : Type*} {l : Filter X} {f : Filter Y}
  {r a b : X → ℝ} {s d : Y → ℝ} {μ : X → Y}

/-- The metric size of a zero-weight section grows more slowly than every
negative power of the absolute value of a local equation of the divisor. -/
def Slow (l : Filter X) (r a : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in l, a x ≤ C * r x ^ (-ε)

theorem Slow.mono (h : Slow l r a) (hab : ∀ᶠ x in l, b x ≤ a x) : Slow l r b := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := h ε hε
  exact ⟨C,hC,(hab.and h).mono fun _ h => h.1.trans h.2⟩

theorem Slow.add (ha : Slow l r a) (hb : Slow l r b) : Slow l r (fun x => a x + b x) := by
  intro ε hε
  obtain ⟨A,hA,ha⟩ := ha ε hε
  obtain ⟨B,hB,hb⟩ := hb ε hε
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with x ax bx
  rw [add_mul]
  exact add_le_add ax bx

theorem Slow.mul (ha : Slow l r a) (hb : Slow l r b) (hr : ∀ᶠ x in l, 0 < r x)
    (hna : ∀ᶠ x in l, 0 ≤ a x) (hnb : ∀ᶠ x in l, 0 ≤ b x) :
    Slow l r (fun x => a x * b x) := by
  intro ε hε
  obtain ⟨A,hA,ha⟩ := ha (ε/2) (half_pos hε)
  obtain ⟨B,hB,hb⟩ := hb (ε/2) (half_pos hε)
  refine ⟨A*B,mul_pos hA hB,?_⟩
  filter_upwards [ha,hb,hr,hna,hnb] with x ax bx rx na nb
  refine (mul_le_mul ax bx nb (na.trans ax)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add rx, show -(ε/2) + -(ε/2) = -ε by ring]

theorem Slow.bounded_mul (h : Slow l r a) {B : ℝ} (hB : 0 < B)
    (hb : ∀ᶠ x in l, b x ≤ B) (ha : ∀ᶠ x in l, 0 ≤ a x) :
    Slow l r (fun x => b x * a x) := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := h ε hε
  refine ⟨B*C,mul_pos hB hC,?_⟩
  filter_upwards [hb,ha,h] with x hx na ax
  rw [mul_assoc]
  exact mul_le_mul hx ax na hB.le

/-- A lower bound by a single power suffices, without any upper bound on
multiplicities given in advance. -/
theorem Slow.pullback (h : Slow f s d) (hμ : Tendsto μ l f) {c : ℝ} (hc : 0 < c)
    {N : ℕ} (hN : 0 < N) (hr : ∀ᶠ x in l, 0 < r x)
    (hl : ∀ᶠ x in l, c * r x ^ N ≤ s (μ x)) : Slow l r (d ∘ μ) := by
  intro δ hδ
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨C,hC,h⟩ := h (δ / N) (div_pos hδ hn)
  refine ⟨C * c ^ (-(δ / N)),mul_pos hC (Real.rpow_pos_of_pos hc _),?_⟩
  filter_upwards [hr,hl,hμ.eventually h] with x hx hle hd
  refine hd.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (mul_pos hc (pow_pos hx N)) hle (neg_nonpos.mpr (div_pos hδ hn).le)) hC.le).trans_eq ?_)
  rw [Real.mul_rpow hc.le (pow_pos hx N).le, ← Real.rpow_natCast,
      ← Real.rpow_mul hx.le, show (N : ℝ) * -(δ / N) = -δ by field_simp, mul_assoc]

/-- For instance, a local equality `up^N = v * (base ∘ μ)` with `v` regular.
The coefficient may vanish at the centre. -/
theorem Slow.pullback_dvd (h : Slow f s d) (hμ : Tendsto μ l f) {B : ℝ} (hB : 0 < B)
    {N : ℕ} (hN : 0 < N) (hr : ∀ᶠ x in l, 0 < r x)
    (hl : ∀ᶠ x in l, r x ^ N ≤ B * s (μ x)) : Slow l r (d ∘ μ) := by
  refine h.pullback hμ (inv_pos.mpr hB) hN hr ?_
  filter_upwards [hl] with x hx
  exact (inv_mul_le_iff₀ hB).mpr hx

/-- Finite sums with coefficients extending continuously through the centre.
The metric may vary: the normed fibre is allowed to depend on the point. -/
theorem Slow.combination {ι : Type*} [Fintype ι] {K : Type*} [NormedField K]
    {V : X → Type*} [∀ x, SeminormedAddCommGroup (V x)] [∀ x, NormedSpace K (V x)]
    {v : ι → (x : X) → V x} {u : ι → X → K} {t : ι → K}
    (hr : ∀ᶠ x in l, 0 < r x) (hv : ∀ i, Slow l r fun x => ‖v i x‖)
    (hu : ∀ i, Tendsto (u i) l (𝓝 (t i))) :
    Slow l r (fun x => ‖∑ i, u i x • v i x‖) := by
  classical
  have step (i : ι) : Slow l r (fun x => ‖u i x • v i x‖) := by
    simp only [norm_smul]
    exact (hv i).bounded_mul (B := ‖t i‖ + 1) (by positivity)
      (((hu i).norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le)
      (Eventually.of_forall fun _ => norm_nonneg _)
  have aux (s : Finset ι) : Slow l r (fun x => ∑ i ∈ s, ‖u i x • v i x‖) := by
    induction s using Finset.induction_on with
    | empty =>
      intro ε hε
      refine ⟨1,one_pos,?_⟩
      filter_upwards [hr] with x hx
      simpa using (Real.rpow_pos_of_pos hx (-ε)).le
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (step i).add ih
  exact (aux Finset.univ).mono (Eventually.of_forall fun x => norm_sum_le _ _)

#print axioms Slow.mul
#print axioms Slow.pullback
#print axioms Slow.pullback_dvd
#print axioms Slow.combination
end Positive.Active.Deng
end
