import DengPowerCocycle
import DengLogFrame

/-! # Rounding the boundary orders of a tensor power

In the convention `|s| ≍ ∏ |zᵢ|⁻ᵇⁱ` up to logarithms, the generator for
weight zero is `∏ zᵢ^⌈n bᵢ⌉ sⁿ`.  The exponent error is in `[0,1)`, not
`(0,1]`.  In particular no pole is introduced when `n bᵢ` is integral.
This argument uses a two-sided bound on a *single* frame before taking
powers, not a family of extensions or a choice of powers for each point. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
namespace RoundGauge
variable {ι : Type}

def order (b : ι → ℝ) (n : ℕ) (i : ι) : ℤ := ⌈(n : ℝ) * b i⌉
def residue (b : ι → ℝ) (n : ℕ) (i : ι) : ℝ := order b n i - (n : ℝ) * b i

theorem residue_mem (b : ι → ℝ) (n : ℕ) (i : ι) : residue b n i ∈ Set.Ico (0 : ℝ) 1 := by
  unfold residue order
  exact ⟨sub_nonneg.mpr (Int.le_ceil _),by linarith [Int.ceil_lt_add_one ((n : ℝ) * b i)]⟩

/-- Local multiplication has only a squarefree zero, never a pole. -/
theorem carry (b : ι → ℝ) (m n : ℕ) (i : ι) :
    order b m i + order b n i - order b (m+n) i ∈ Set.Icc (0 : ℤ) 1 := by
  have h := residue_mem b m i
  have k := residue_mem b n i
  have t := residue_mem b (m+n) i
  simp only [Set.mem_Ico,residue,Nat.cast_add,add_mul] at h k t
  have h₁ : (-1 : ℝ) < (order b m i : ℝ) + order b n i - order b (m+n) i := by linarith
  have h₂ : (order b m i : ℝ) + order b n i - order b (m+n) i < 2 := by linarith
  have h₃ : -1 < order b m i + order b n i - order b (m+n) i := by exact_mod_cast h₁
  have h₄ : order b m i + order b n i - order b (m+n) i < 2 := by exact_mod_cast h₂
  constructor <;> omega

variable [Fintype ι]

def adjust (t : ι → ℤ) (z : ι → ℂ) : ℂ := ∏ i, z i ^ t i

theorem adjust_ne {z : ι → ℂ} (hz : ∀ i, z i ≠ 0) (t : ι → ℤ) : adjust t z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i)

private theorem hol_zpow {X : Type} [TopologicalSpace X] [Plots X] {f : X → ℂ}
    {x : X} (hf : HolAt f x) (h : f x ≠ 0) (t : ℤ) : HolAt (fun q => f q ^ t) x := by
  cases t with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using hf.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hf.pow (n+1)).inv (pow_ne_zero _ h)

theorem hol_adjust {X : Type} [TopologicalSpace X] [Plots X] {φ : X → ι → ℂ}
    {x : X} (hf : HolAt φ x) (h : ∀ i, φ x i ≠ 0) (t : ι → ℤ) :
    HolAt (fun q => adjust t (φ q)) x :=
  RegAt.prod (f := fun i q => φ q i ^ t i) fun i _ => hol_zpow (regAt_pi.mp hf i) (h i) _

theorem adjust_mul {z : ι → ℂ} (hz : ∀ i, z i ≠ 0) (t s : ι → ℤ) :
    adjust t z * adjust s z = adjust (fun i => t i + s i) z := by
  unfold adjust
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (zpow_add₀ (hz i) _ _).symm

theorem adjust_inv {z : ι → ℂ} (t : ι → ℤ) : (adjust t z)⁻¹ = adjust (fun i => -t i) z := by
  simp only [adjust,zpow_neg,Finset.prod_inv_distrib]

theorem power_size {z : ι → ℂ} (hz : ∀ i, z i ≠ 0) (t : ι → ℤ) (b k : ι → ℝ) (n : ℕ) :
    ‖adjust t z‖ * logFrameSize b k z ^ n =
      logFrameSize (fun i => (t i : ℝ) + n * b i) (fun i => n * k i) z := by
  unfold logFrameSize adjust
  rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := norm_pos_iff.mpr (hz i)
  dsimp only
  rw [norm_zpow, mul_pow, ← Real.rpow_intCast, Real.rpow_add h, mul_comm (n : ℝ) (b i),
    mul_comm (n : ℝ) (k i),Real.rpow_mul_natCast h.le, Real.rpow_mul_natCast (by positivity),mul_assoc]

theorem power_bound {z : ι → ℂ} (hz : ∀ i, z i ≠ 0) (t : ι → ℤ) (b k : ι → ℝ) (n : ℕ)
    {l A : ℝ} (hl : 0 ≤ l) (he : l ≤ A * logFrameSize b k z) :
    ‖adjust t z‖ * l ^ n ≤ A ^ n *
      logFrameSize (fun i => (t i : ℝ) + n * b i) (fun i => n * k i) z := by
  rw [← power_size hz t b k n, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by rw [← mul_pow]; exact pow_le_pow_left₀ hl he _) (norm_nonneg _)


open MetricCocycle
variable {Y : SchFT ℂ} {D : Set Y.X} {y : Y.ratPt} {U : Set Y.ratPt}
    {φ : Y.ratPt → ι → ℂ}

/-- The adjusted generator simultaneously satisfies the two estimates
at all centres in the open chart, even when some coordinates become units. -/
theorem adapted_of_bounds (hD : IsClosed D) (a : Equation D y) (ho : IsOpen U)
    (he : ∀ p, a.evalFn p = ∏ i, φ p i) (hU : U ⊆ a.logLocus φ)
    (l : Off D → ℝ) (b k t : ι → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hl : ∀ p : Off D, p.val ∈ U → 0 ≤ l p)
    (hu : ∀ p : Off D, p.val ∈ U → l p ≤ A * logFrameSize (fun i => -b i) k (φ p.val))
    (hd : ∀ p : Off D, p.val ∈ U → (l p)⁻¹ ≤ B * logFrameSize b t (φ p.val)) (n : ℕ) :
    Adapted D U (fun p => ‖adjust (order b n) (φ p.val)‖ * (l p) ^ n) := by
  intro z hz _ d
  obtain ⟨hφ,c,hc⟩ := hU hz
  have he' (p : Y.ratPt) : c.evalFn p = ∏ i, φ p i := by
    rw [Equation.evalFn,hc]; exact he p
  let r (i : ι) (p : Off D) := ‖φ p.val i‖
  have hr (i : ι) : ∀ᶠ p in punct D z, 0 < r i p ∧ r i p ≤ ‖φ z i‖ + 1 := by
    have hi := ((continuous_apply i).continuousAt.comp hφ.continuousAt).norm
    filter_upwards [(punct_val _ _).eventually (c.pos hD),
      (punct_nhds _ _).eventually (hi.tendsto.eventually_lt_const (lt_add_one _))] with p hp hu'
    change 0 < c.radius p.val at hp
    rw [c.radius_eq_prod_norm he'] at hp
    have hne := Finset.prod_ne_zero_iff.mp hp.ne' i (Finset.mem_univ i)
    exact ⟨lt_of_le_of_ne (norm_nonneg _) hne.symm,hu'.le⟩
  have hne : ∀ᶠ p in punct D z, ∀ i, φ p.val i ≠ 0 :=
    eventually_all.mpr fun i => (hr i).mono fun _ hp => norm_pos_iff.mp hp.1
  have hv := punct_mem D (ho.mem_nhds hz)
  constructor
  · apply (Slow.off_equation_iff hD c d _).mp
    intro ε hε
    let w := fun i => -((order b n i : ℝ) + n * -b i)
    have gap (i : ι) : w i < ε := by
      have h := (residue_mem b n i).1
      unfold residue at h
      unfold w; rw [mul_neg]; linarith
    obtain ⟨C,hC,h⟩ := weighted_log_prod_bound (fun i => n * k i) hr gap
    refine ⟨A ^ n * C,mul_pos (pow_pos hA _) hC,?_⟩
    filter_upwards [hne,hv,h] with p hp hq hx
    rw [c.radius_eq_prod_norm he',mul_assoc]
    refine (power_bound hp (order b n) (fun i => -b i) k n (hl p hq) (hu p hq)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_pos hA _).le
    simpa only [logFrameSize,w,neg_neg,r] using hx
  · let w := fun i => -((-(order b n i) : ℤ) : ℝ) - n * b i
    have gap (i : ι) : w i < 1 := by
      simpa only [w,Int.cast_neg,neg_neg,residue] using (residue_mem b n i).2
    obtain ⟨β,C,hβ,hC,h⟩ := log_prod_subpolar (fun i => n * t i) hr gap
    obtain ⟨K,hK,hk⟩ := Equation.rpow_compare hD c d (-β)
    refine ⟨β,B ^ n * (C * K),hβ,mul_pos (pow_pos hB _) (mul_pos hC hK),?_⟩
    filter_upwards [hne,hv,h,(punct_val _ _).eventually hk] with p hp hq hx hy
    rw [mul_inv, ← norm_inv,adjust_inv, ← inv_pow, mul_assoc (B^n)]
    refine (power_bound hp (fun i => -order b n i) b t n (inv_nonneg.mpr (hl p hq)) (hd p hq)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_pos hB _).le
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy hC.le)
    rw [c.radius_eq_prod_norm he']
    simpa only [logFrameSize,w,neg_sub,sub_neg_eq_add,neg_neg,r,sub_eq_add_neg,neg_add,
      add_comm] using hx

#print axioms carry
#print axioms hol_adjust
#print axioms power_size
#print axioms adapted_of_bounds
end RoundGauge
end Positive.Active.Deng
end
