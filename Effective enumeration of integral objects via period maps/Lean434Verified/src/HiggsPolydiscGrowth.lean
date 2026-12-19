import HiggsDiscGrowth

/-! # §4.3. Uniform Hodge growth on a mixed logarithmic polydisc

The one-disc Schwarz radius compares two Hodge forms *relative to each other*.
We keep this normalization through every slice of the polydisc. Only after
multiplying the comparisons do we use a fixed norm, at a single base point.
The ordinary coordinates range over closed subdiscs, including their centres.
-/
noncomputable section
open Filter Topology Metric Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter
namespace Higgs.Plucker

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V}

private theorem compare_mul {x y z a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ≤ a * y ∧ y ≤ a * x) (g : y ≤ b * z ∧ z ≤ b * y) :
    x ≤ a * b * z ∧ z ≤ a * b * x := by
  constructor
  · rw [mul_assoc]; exact h.1.trans (mul_le_mul_of_nonneg_left g.1 ha)
  · rw [mul_comm a b,mul_assoc]; exact g.2.trans (mul_le_mul_of_nonneg_left h.2 hb)

private theorem compare_enlarge {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hab : a ≤ b)
    (h : x ≤ a * y ∧ y ≤ a * x) : x ≤ b * y ∧ y ≤ b * x :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hab hy),h.2.trans (mul_le_mul_of_nonneg_right hab hx)⟩

/-- A bounded segment at positive distance from the boundary costs a fixed
number of Schwarz steps. The bound precedes the choice of map and segment. -/
private theorem bounded_segment (M : Model V) {R : ℝ} (hR : 0 < R) (L : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : Set ℂ), Convex ℝ D → ∀ F : ℂ → Flag M,
      (∀ x ∈ D, ∀ y, dist y x ≤ R → HAt F y) → ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ L → ∀ v,
        hodgeSq (F y) v ≤ C * hodgeSq (F x) v ∧ hodgeSq (F x) v ≤ C * hodgeSq (F y) v := by
  obtain ⟨δ,hδ,hd⟩ := uniform_hodge_radius M
  obtain ⟨N,hN⟩ := exists_nat_gt (L / (R * δ))
  refine ⟨2 ^ N,one_le_pow₀ (by norm_num),fun D hD F hf x hx y hy hl v ↦ ?_⟩
  have h : dist x y ≤ N * (R * δ) := hl.trans ((div_lt_iff₀ (mul_pos hR hδ)).mp hN).le
  clear hN hl
  induction N generalizing y with
  | zero =>
    have he : x = y := dist_le_zero.mp (by simpa using h)
    simp [he]
  | succ N ih =>
    rw [Nat.cast_succ] at h
    let t : ℝ := N / (N + 1 : ℝ)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by unfold t; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    let z := AffineMap.lineMap x y t
    have hz := hD.lineMap_mem hx hy ht
    have h₁ : dist x z ≤ N * (R * δ) := by
      rw [dist_comm,dist_lineMap_left,Real.norm_of_nonneg ht.1]
      refine (mul_le_mul_of_nonneg_left h ht.1).trans_eq ?_
      unfold t
      field_simp
    have h₂ : dist y z ≤ R * δ := by
      rw [dist_comm,dist_lineMap_right,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2)).trans_eq ?_
      unfold t
      field_simp
      ring
    rw [pow_succ']
    exact compare_mul (by norm_num) (by positivity) (hd F z R (hf z hz) y h₂ v) (ih z hz h₁)

/-- Compact ordinary coordinate. The centre flag need not stay in a compact
set when the other coordinates degenerate. -/
theorem uniform_hodge_subdisc (M : Model V) {s ρ : ℝ} (hs : 0 ≤ s) (hsρ : s < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ F : ℂ → Flag M, (∀ z, ‖z‖ < ρ → HAt F z) →
      ∀ z, ‖z‖ ≤ s → ∀ v, hodgeSq (F z) v ≤ C * hodgeSq (F 0) v ∧
        hodgeSq (F 0) v ≤ C * hodgeSq (F z) v := by
  obtain ⟨C,hC,h⟩ := bounded_segment M (half_pos (sub_pos.mpr hsρ)) s
  refine ⟨C,hC,fun F hf z hz ↦ h _ (convex_closedBall (0 : ℂ) s) F ?_
    0 (mem_closedBall_self hs) z (by simpa using hz) (by simpa using hz)⟩
  intro x hx y hy
  apply hf
  rw [mem_closedBall,dist_zero_right] at hx
  have hxy := dist_triangle y x 0
  rw [dist_zero_right,dist_zero_right] at hxy
  linarith

/-- Scale the distance from the boundary of the half-plane geometrically,
starting at any real `d > c`. No absolute bound for a slice enters here. -/
private theorem radial_steps (M : Model V) :
    ∃ m : ℕ, ∀ {c d : ℝ}, c < d → ∀ F : ℂ → Flag M, (∀ z : ℂ, c < z.re → HAt F z) →
      ∀ x : ℝ, d ≤ x → ∀ v,
        hodgeSq (F x) v ≤ 2 * ((x - c) / (d - c)) ^ m * hodgeSq (F d) v ∧
        hodgeSq (F d) v ≤ 2 * ((x - c) / (d - c)) ^ m * hodgeSq (F x) v := by
  obtain ⟨δ,hδ,hd⟩ := uniform_hodge_radius M
  let b := 1 + δ / 2
  have hb : 1 < b := by unfold b; linarith
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) hb
  refine ⟨m,fun {c d} hcd F hf x hx v ↦ ?_⟩
  have hdc := sub_pos.mpr hcd
  let a (n : ℕ) := c + b ^ n * (d - c)
  have ha (n) : d ≤ a n := by
    have h := le_mul_of_one_le_left hdc.le (one_le_pow₀ (n := n) hb.le)
    unfold a; linarith
  have step (n : ℕ) (t : ℝ) (ht : a n ≤ t) (ht' : t ≤ a (n + 1)) :
      hodgeSq (F t) v ≤ 2 * hodgeSq (F (a n)) v ∧ hodgeSq (F (a n)) v ≤ 2 * hodgeSq (F t) v := by
    apply hd F (a n) ((a n - c) / 2) _ t _ v
    · intro y hy
      apply hf
      rw [dist_comm,dist_eq_norm] at hy
      have h := (le_abs_self _).trans ((Complex.abs_re_le_norm ((a n : ℂ) - y)).trans hy)
      rw [Complex.sub_re,Complex.ofReal_re] at h
      linarith [ha n]
    · rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht)]
      have e : a (n + 1) = a n + (a n - c) / 2 * δ := by
        unfold a; rw [pow_succ]; unfold b; ring
      linarith
  have chain (n : ℕ) : hodgeSq (F (a n)) v ≤ 2 ^ n * hodgeSq (F d) v ∧
      hodgeSq (F d) v ≤ 2 ^ n * hodgeSq (F (a n)) v := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have h : a n ≤ a (n + 1) := add_le_add_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.le (Nat.le_succ n)) hdc.le) _
      rw [pow_succ']
      exact compare_mul (by norm_num) (by positivity) (step n _ h le_rfl) ih
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near ((one_le_div hdc).mpr (by linarith : d - c ≤ x - c)) hb
  have lo : a n ≤ x := by unfold a; linarith [(le_div_iff₀ hdc).mp hl]
  have up : x ≤ a (n+1) := by unfold a; linarith [(div_lt_iff₀ hdc).mp hu]
  have hn : (2 : ℝ) ^ n ≤ ((x - c) / (d - c)) ^ m := by
    refine (pow_le_pow_left₀ (by norm_num) hm.le n).trans ?_
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (one_pos.trans hb).le _) hl _
  exact compare_enlarge (hodgeSq_nonneg ..) (hodgeSq_nonneg ..)
    (mul_le_mul_of_nonneg_left hn (by norm_num))
    (compare_mul (by norm_num) (by positivity) (step n x lo up) (chain n))

/-- No restriction on winding. Travel out to a real coordinate where the
whole imaginary displacement costs one Schwarz step, then return on the
translated horizontal ray. Both rays are controlled relative to their ends. -/
theorem uniform_hodge_halfPlane (M : Model V) :
    ∃ m : ℕ, ∀ {c d : ℝ}, c < d → ∃ C : ℝ, 1 ≤ C ∧
      ∀ F : ℂ → Flag M, (∀ z : ℂ, c < z.re → HAt F z) → ∀ z : ℂ, d ≤ z.re → ∀ v,
        hodgeSq (F z) v ≤ C * (1 + ‖z‖) ^ m * hodgeSq (F d) v ∧
        hodgeSq (F d) v ≤ C * (1 + ‖z‖) ^ m * hodgeSq (F z) v := by
  obtain ⟨δ,hδ,hd⟩ := uniform_hodge_radius M
  obtain ⟨m,hm⟩ := radial_steps M
  refine ⟨m + m,fun {c d} hcd ↦ ?_⟩
  have hdc := sub_pos.mpr hcd
  let B := (1 + |c| + 2 / δ) / (d - c)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨max 1 (8 * B ^ (m + m)),le_max_left ..,fun F hf z hz v ↦ ?_⟩
  let X := z.re + (2 / δ) * |z.im|
  have hx : z.re ≤ X := le_add_of_nonneg_right (by positivity)
  have hxc := sub_pos.mpr (hcd.trans_le (hz.trans hx))
  let t : ℂ := (z.im : ℂ) * Complex.I
  have hh : ∀ w : ℂ, c < w.re → HAt (F ∘ fun u ↦ u + t) w := by
    intro w hw
    have ha : AnalyticAt ℂ (id : ℂ → ℂ) w := analyticAt_id
    have ht : AnalyticAt ℂ (fun _ : ℂ ↦ t) w := analyticAt_const
    let g (u : ℂ) := u + t
    have hg : AnalyticAt ℂ g w := ha.add ht
    exact (hf (g w) (by simpa [g,t] using hw)).comp hg
  have h₁ := hm hcd F hf X (hz.trans hx) v
  have h₂ := hm (hcd.trans_le hz) _ hh X hx v
  simp only [Function.comp_apply,show (z.re : ℂ) + t = z by simp [t]] at h₂
  have h₃ := hd F X ((X - c) / 2) (by
    intro y hy
    apply hf
    rw [dist_comm,dist_eq_norm] at hy
    have h := (le_abs_self _).trans ((Complex.abs_re_le_norm ((X : ℂ) - y)).trans hy)
    rw [Complex.sub_re,Complex.ofReal_re] at h
    linarith) (X + t) (by
      rw [dist_eq_norm,add_sub_cancel_left]
      simp only [t,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      unfold X
      field_simp
      nlinarith [mul_pos (sub_pos.mpr (hcd.trans_le hz)) hδ]) v
  have hzc := sub_pos.mpr (hcd.trans_le hz)
  have he : (X - c) / (d - c) ≤ B * (1 + ‖z‖) := by
    unfold B
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hdc]
    unfold X
    nlinarith [(le_abs_self z.re).trans (Complex.abs_re_le_norm z), neg_le_abs c,
      (by positivity : 0 ≤ 2 / δ),
      mul_nonneg (abs_nonneg c) (norm_nonneg z),
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (by positivity : 0 ≤ 2 / δ)]
  have hle : (X - c) / (z.re - c) ≤ B * (1 + ‖z‖) :=
    (div_le_div_of_nonneg_left hxc.le hdc (by linarith)).trans he
  have ha := compare_mul (by norm_num) (by positivity) h₃ h₁
  have hs := compare_mul (by positivity) (by positivity) (And.intro h₂.2 h₂.1) ha
  refine compare_enlarge (hodgeSq_nonneg ..) (hodgeSq_nonneg ..) ?_ hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  rw [mul_assoc (8 : ℝ),← mul_pow,pow_add]
  have hm₁ := pow_le_pow_left₀ (by positivity) he m
  have hm₂ := pow_le_pow_left₀ (by positivity) hle m
  convert mul_le_mul_of_nonneg_left (mul_le_mul hm₂ hm₁ (by positivity) (by positivity))
    (by norm_num : (0 : ℝ) ≤ 8) using 1
  ring

private theorem norm_strip {z : ℂ} {W : ℝ} (hi : |z.im| ≤ W) :
    1 + ‖z‖ ≤ (1 + |W|) * (1 + |z.re|) := by
  nlinarith [Complex.norm_le_abs_re_add_abs_im z,le_abs_self W,
    mul_nonneg (abs_nonneg W) (abs_nonneg z.re)]

/-- Relative strip estimate, uniform over all slices. In contrast to comparing
with a background norm on each disc, the constant is chosen *before* `F`. -/
theorem uniform_hodge_strip (M : Model V) :
    ∃ m : ℕ, ∀ {c d : ℝ}, c < d → ∀ W : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ F : ℂ → Flag M, (∀ z : ℂ, c < z.re → HAt F z) →
      ∀ z : ℂ, d ≤ z.re → |z.im| ≤ W → ∀ v,
        hodgeSq (F z) v ≤ C * (1 + |z.re|) ^ m * hodgeSq (F d) v ∧
        hodgeSq (F d) v ≤ C * (1 + |z.re|) ^ m * hodgeSq (F z) v := by
  obtain ⟨m,hm⟩ := uniform_hodge_halfPlane M
  refine ⟨m,fun {c d} hcd W ↦ ?_⟩
  obtain ⟨K,hK,h⟩ := hm hcd
  refine ⟨K * (1 + |W|) ^ m,
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg W))),
    fun F hf z hz hi v ↦ ?_⟩
  refine compare_enlarge (hodgeSq_nonneg ..) (hodgeSq_nonneg ..) ?_ (h F hf z hz v)
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (norm_strip hi) m)
    (zero_le_one.trans hK)

variable {n : ℕ}

/-- Replace coordinates in a finite set, keeping the same vector throughout.
The one-variable estimates must hold for *every* horizontal slice. -/
private theorem telescope_coordinates {D : Fin n → Set ℂ} {x z : Cn n} {K : Fin n → ℝ}
    (hx : ∀ i, x i ∈ D i) (hz : ∀ i, z i ∈ D i) (hK : ∀ i, 0 ≤ K i)
    (step : ∀ i, ∀ g : ℂ → Flag M, (∀ w ∈ D i, HAt g w) → ∀ v,
      hodgeSq (g (z i)) v ≤ K i * hodgeSq (g (x i)) v ∧
        hodgeSq (g (x i)) v ≤ K i * hodgeSq (g (z i)) v)
    {F : Cn n → Flag M} (hf : ∀ y, (∀ i, y i ∈ D i) → HAt F y) (v : V) :
    hodgeSq (F z) v ≤ (∏ i, K i) * hodgeSq (F x) v ∧
      hodgeSq (F x) v ≤ (∏ i, K i) * hodgeSq (F z) v := by
  let p (S : Finset (Fin n)) : Cn n := fun i ↦ if i ∈ S then z i else x i
  have hp (S : Finset (Fin n)) :
      hodgeSq (F (p S)) v ≤ (∏ i ∈ S, K i) * hodgeSq (F x) v ∧
        hodgeSq (F x) v ≤ (∏ i ∈ S, K i) * hodgeSq (F (p S)) v := by
    induction S using Finset.induction_on with
    | empty => simp [p]
    | @insert i S hi ih =>
      let f (w : ℂ) : Cn n := fun j ↦ if j = i then w else p S j
      have ha (w) : AnalyticAt ℂ f w := by
        apply analyticAt_pi_iff.mpr
        intro j
        by_cases hj : j = i
        · simp only [hj,ite_true]; exact analyticAt_id
        · simp only [ite_eq_right hj]; exact analyticAt_const
      have hh (w) (hw : w ∈ D i) : HAt (F ∘ f) w := by
        refine (hf (f w) ?_).comp (ha w)
        intro j
        by_cases hj : j = i
        · simpa [f,hj] using hw
        · simpa only [f,ite_eq_right hj] using (show p S j ∈ D j by
            unfold p; split; exact hz j; exact hx j)
      have h := step i (F ∘ f) hh v
      have he : f (z i) = p (insert i S) := by
        ext j
        by_cases hj : j = i <;> simp [p,f,hj]
      have he' : f (x i) = p S := by
        ext j
        by_cases hj : j = i <;> simp [p,f,hj,hi]
      simp only [Function.comp_apply,he,he'] at h
      rw [Finset.prod_insert hi]
      exact compare_mul (hK i) (Finset.prod_nonneg fun j _ ↦ hK j) h ih
  simpa [p] using hp Finset.univ

end Higgs.Plucker

namespace PolyDisc
variable {n : ℕ} (A : Finset (Fin n)) {ρ s : ℝ}

/-- Only the coordinates in `A` are punctured. -/
def sncBox (ρ : ℝ) : Set (Cn n) := {t | ∀ i, ‖t i‖ < ρ ∧ (i ∈ A → t i ≠ 0)}

/-- A smaller box with the outer circles included but the same divisors removed. -/
def sncSubbox (s : ℝ) : Set (Cn n) := {t | ∀ i, ‖t i‖ ≤ s ∧ (i ∈ A → t i ≠ 0)}

def logDomain (ρ : ℝ) (i : Fin n) : Set ℂ :=
  if i ∈ A then {z | -Real.log ρ < z.re} else ball 0 ρ

def logBox (ρ : ℝ) : Set (Cn n) := {z | ∀ i, z i ∈ logDomain A ρ i}

def logCenter (s : ℝ) : Cn n := fun i ↦ if i ∈ A then ((-Real.log s : ℝ) : ℂ) else 0

/-- The entire inverse image of a smaller box; no bound on winding. -/
def logSubbox (s : ℝ) : Set (Cn n) := {z | ∀ i, if i ∈ A then
  -Real.log s ≤ (z i).re else ‖z i‖ ≤ s}

/-- A product of half-strips and ordinary closed discs, not a diagonal sector. -/
def logWindow (s W : ℝ) : Set (Cn n) := {z | ∀ i, if i ∈ A then
  -Real.log s ≤ (z i).re ∧ |(z i).im| ≤ W else ‖z i‖ ≤ s}

def logProjection (z : Cn n) : Cn n := fun i ↦ if i ∈ A then Complex.exp (-(z i)) else z i

def logBranch (t : Cn n) : Cn n := fun i ↦ if i ∈ A then -Complex.log (t i) else t i

@[simp] theorem sncBox_univ : sncBox (Finset.univ : Finset (Fin n)) ρ = puncturedBox n ρ := by
  ext t
  simp [sncBox,puncturedBox,TransverseOrders.punctured,and_comm]

@[simp] theorem sncBox_empty : sncBox (∅ : Finset (Fin n)) ρ = interiorBox n ρ := by
  simp [sncBox,interiorBox]

theorem logBox_open : IsOpen (logBox A ρ) := by
  simp only [logBox,Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  have h : IsOpen (logDomain A ρ i) := by
    unfold logDomain
    split
    · exact isOpen_lt continuous_const Complex.continuous_re
    · exact isOpen_ball
  exact h.preimage (continuous_apply i)

theorem logBox_convex : Convex ℝ (logBox A ρ) := by
  have h (i : Fin n) : Convex ℝ (logDomain A ρ i) := by
    unfold logDomain
    split
    · exact convex_halfSpace_re_gt _
    · exact convex_ball _ _
  simpa only [logBox,Set.pi,Set.mem_univ,true_implies] using
    (convex_pi (s := Set.univ) (t := logDomain A ρ) (fun i _ ↦ h i))

theorem logCenter_mem (hs : 0 < s) (hsρ : s < ρ) : logCenter A s ∈ logBox A ρ := by
  intro i
  by_cases hi : i ∈ A
  · simpa [logCenter,logDomain,hi] using Real.log_lt_log hs hsρ
  · simpa [logCenter,logDomain,hi] using hs.trans hsρ

theorem logProjection_analytic (z : Cn n) : AnalyticAt ℂ (logProjection A) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  have h : AnalyticAt ℂ (fun x : Cn n ↦ x i) z :=
    (ContinuousLinearMap.proj i : Cn n →L[ℂ] ℂ).analyticAt z
  by_cases hi : i ∈ A
  · simp only [logProjection,ite_eq_left hi]; exact h.neg.cexp
  · simp only [logProjection,ite_eq_right hi]; exact h

variable {A} {t z : Cn n} {W : ℝ}

theorem logWindow_subbox : logWindow A s W ⊆ logSubbox A s := by
  intro z hz i
  have hi := hz i
  by_cases h : i ∈ A
  · simp only [ite_eq_left h] at hi ⊢; exact hi.1
  · simpa only [ite_eq_right h] using hi

theorem logSubbox_subset (hs : 0 < s) (hsρ : s < ρ) : logSubbox A s ⊆ logBox A ρ := by
  intro z hz i
  have hi := hz i
  by_cases h : i ∈ A
  · simp only [ite_eq_left h] at hi
    simpa only [logDomain,ite_eq_left h,Set.mem_ofPred_eq] using
      (neg_lt_neg (Real.log_lt_log hs hsρ)).trans_le hi
  · simp only [ite_eq_right h] at hi
    simpa [logDomain,h] using hi.trans_lt hsρ

theorem logWindow_subset (hs : 0 < s) (hsρ : s < ρ) : logWindow A s W ⊆ logBox A ρ :=
  logWindow_subbox.trans (logSubbox_subset hs hsρ)

theorem logProjection_mem (hρ : 0 < ρ) (hz : z ∈ logBox A ρ) : logProjection A z ∈ sncBox A ρ := by
  intro i
  have hi := hz i
  by_cases h : i ∈ A
  · simp only [logDomain,ite_eq_left h,Set.mem_ofPred_eq] at hi
    simp only [logProjection,ite_eq_left h,Complex.norm_exp,Complex.neg_re]
    exact ⟨(Real.lt_log_iff_exp_lt hρ).mp (neg_lt.mp hi),fun _ ↦ Complex.exp_ne_zero _⟩
  · simpa [logProjection,logDomain,h] using hi

theorem preimage_sncBox (hρ : 0 < ρ) : logProjection A ⁻¹' sncBox A ρ = logBox A ρ := by
  ext z
  refine ⟨fun hz i ↦ ?_,logProjection_mem hρ⟩
  have hi := (hz i).1
  by_cases h : i ∈ A
  · simp only [logProjection,ite_eq_left h,Complex.norm_exp,Complex.neg_re] at hi
    simp only [logDomain,ite_eq_left h,Set.mem_ofPred_eq]
    exact neg_lt.mpr ((Real.lt_log_iff_exp_lt hρ).mpr hi)
  · simpa [logDomain,logProjection,h] using hi

private def boxPi (U : Fin n → Set ℂ) :
    {x : Cn n // ∀ i, x i ∈ U i} ≃ₜ ((i : Fin n) → ↥(U i)) where
  toFun x i := ⟨x.val i,x.property i⟩
  invFun x := ⟨fun i ↦ (x i).val,fun i ↦ (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by fun_prop

private def splitPair (X Y : Fin n → Type) [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] :
    ((i : Fin n) → X i × Y i) ≃ₜ ((i : Fin n) → X i) × ((i : Fin n) → Y i) where
  toFun x := (fun i ↦ (x i).1,fun i ↦ (x i).2)
  invFun x i := (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Multiply the evenly covered neighbourhoods. Finiteness is essential both
for openness of the box and for discreteness of the product of the fibres. -/
private theorem evenly_box (f : Fin n → ℂ → ℂ) (x : Cn n)
    (hf : ∀ i, IsEvenlyCovered (f i) (x i) (f i ⁻¹' {x i})) :
    IsEvenlyCovered (fun z : Cn n ↦ fun i ↦ f i (z i)) x ((i : Fin n) → ↥(f i ⁻¹' {x i})) := by
  let : ∀ i, DiscreteTopology ↥(f i ⁻¹' {x i}) := fun i ↦ (hf i).1
  choose U hx hu hv H he using fun i ↦ (hf i).2
  have op (W : Fin n → Set ℂ) (ho : ∀ i, IsOpen (W i)) : IsOpen {z : Cn n | ∀ i, z i ∈ W i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ (ho i).preimage (continuous_apply i)
  refine ⟨inferInstance,{y : Cn n | ∀ i, y i ∈ U i},hx,op U hu,op (fun i ↦ f i ⁻¹' U i) hv,?_,?_⟩
  · exact (boxPi (fun i ↦ f i ⁻¹' U i)).trans ((Homeomorph.piCongrRight H).trans
      ((splitPair _ _).trans ((boxPi U).symm.prodCongr (.refl _))))
  · intro y
    exact funext fun i ↦ he i ⟨y.val i,y.property i⟩

/-- The exponential on the normal axes and identity on all remaining axes
really give a covering over the mixed box, with no cuts removed. -/
theorem logProjection_coveringOn : IsCoveringMapOn (logProjection A) (sncBox A ρ) := by
  let f (i : Fin n) (w : ℂ) := if i ∈ A then Complex.exp (-w) else w
  intro x hx
  refine (evenly_box f x ?_).to_isEvenlyCovered_preimage
  intro i
  by_cases h : i ∈ A
  · rw [show f i = Complex.exp ∘ Homeomorph.neg ℂ by funext w; simp [f,h]]
    exact (Complex.isCoveringMapOn_exp.comp_homeomorph (Homeomorph.neg ℂ)) _ ((hx i).2 h)
  · rw [show f i = id by funext w; simp [f,h]]
    refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ?_
    refine ⟨inferInstance,Set.univ,trivial,isOpen_univ,isOpen_univ,?_,?_⟩
    · exact { toFun := fun y ↦ (y,()), invFun := Prod.fst, left_inv := fun _ ↦ rfl,
              right_inv := fun _ ↦ rfl, continuous_toFun := continuous_id.prodMk continuous_const,
              continuous_invFun := continuous_fst }
    · exact fun _ ↦ rfl

theorem logProjection_covering (hρ : 0 < ρ) :
    IsCoveringMap (fun z : logBox A ρ ↦ (⟨_,logProjection_mem hρ z.property⟩ : sncBox A ρ)) :=
  ((logProjection_coveringOn (A := A)).isCoveringMap_restrictPreimage (sncBox A ρ)).comp_homeomorph
    (Homeomorph.setCongr (preimage_sncBox hρ).symm)

theorem logBranch_mem (ht : t ∈ sncBox A ρ) : logBranch A t ∈ logBox A ρ := by
  intro i
  by_cases hi : i ∈ A
  · simpa [logBranch,logDomain,hi,Complex.log_re] using
      Real.log_lt_log (norm_pos_iff.mpr ((ht i).2 hi)) (ht i).1
  · simpa [logBranch,logDomain,hi] using (ht i).1

theorem logProjection_branch (ht : t ∈ sncBox A ρ) : logProjection A (logBranch A t) = t := by
  ext i
  by_cases hi : i ∈ A
  · simp [logProjection,logBranch,hi,Complex.exp_log ((ht i).2 hi)]
  · simp [logProjection,logBranch,hi]

theorem logBranch_window (ht : t ∈ sncSubbox A s) : logBranch A t ∈ logWindow A s Real.pi := by
  intro i
  by_cases hi : i ∈ A
  · simp only [logBranch,ite_eq_left hi,Complex.neg_re,Complex.log_re,neg_le_neg_iff,
      Complex.neg_im,Complex.log_im,abs_neg]
    exact ⟨Real.log_le_log (norm_pos_iff.mpr ((ht i).2 hi)) (ht i).1,Complex.abs_arg_le_pi _⟩
  · simpa [logBranch,hi] using (ht i).1

end PolyDisc

namespace Higgs.Plucker
open PolyDisc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {n : ℕ} {A : Finset (Fin n)} {s ρ : ℝ}

/-- Uniform two-sided product estimate upstairs. The exponent depends only on
`M`. The per-coordinate constant depends on `M, s, ρ`, not on the map,
number or subset of punctures, or values of any of the other coordinates. -/
theorem uniform_hodge_logCover (M : Model V) :
    ∃ m : ℕ, ∀ {s ρ : ℝ}, 0 < s → s < ρ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n : ℕ} (A : Finset (Fin n)) (F : Cn n → Flag M), (∀ y ∈ logBox A ρ, HAt F y) →
      ∀ z ∈ logSubbox A s, ∀ v,
        hodgeSq (F z) v ≤ (C ^ n * ∏ i ∈ A, (1 + ‖z i‖) ^ m) * hodgeSq (F (logCenter A s)) v ∧
        hodgeSq (F (logCenter A s)) v ≤ (C ^ n * ∏ i ∈ A, (1 + ‖z i‖) ^ m) * hodgeSq (F z) v := by
  obtain ⟨m,hm⟩ := uniform_hodge_halfPlane M
  refine ⟨m,fun {s ρ} hs hsρ ↦ ?_⟩
  obtain ⟨B,hB,hb⟩ := hm (neg_lt_neg (Real.log_lt_log hs hsρ))
  obtain ⟨D,hD,hd⟩ := uniform_hodge_subdisc M hs.le hsρ
  let C := max B D
  have hC : 1 ≤ C := hB.trans (le_max_left ..)
  refine ⟨C,hC,fun {n} A F hf z hz v ↦ ?_⟩
  let K (i : Fin n) := C * (if i ∈ A then (1 + ‖z i‖) ^ m else 1)
  have hk (i : Fin n) : 0 ≤ K i := by
    apply mul_nonneg (zero_le_one.trans hC)
    split <;> positivity
  have hp : ∏ i, K i = C ^ n * ∏ i ∈ A, (1 + ‖z i‖) ^ m := by
    simp only [K,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [Finset.prod_ite_mem,Finset.univ_inter]
  rw [← hp]
  refine telescope_coordinates (D := logDomain A ρ) (logCenter_mem A hs hsρ)
    (logSubbox_subset hs hsρ hz) hk ?_ hf v
  intro i g hg w
  have hi := hz i
  by_cases h : i ∈ A
  · simp only [ite_eq_left h] at hi
    simp only [logCenter,K,ite_eq_left h]
    refine compare_enlarge (hodgeSq_nonneg ..) (hodgeSq_nonneg ..)
      (mul_le_mul_of_nonneg_right (le_max_left B D) (by positivity)) (hb g ?_ _ hi w)
    intro y hy
    exact hg y (by simpa [logDomain,h] using hy)
  · simp only [ite_eq_right h] at hi
    simp only [logCenter,K,ite_eq_right h,mul_one]
    refine compare_enlarge (hodgeSq_nonneg ..) (hodgeSq_nonneg ..)
      (le_max_right B D) (hd g ?_ _ hi w)
    intro y hy
    exact hg y (by simpa [logDomain,h] using hy)

private theorem window_product {z : Cn n} {W : ℝ} (hz : z ∈ logWindow A s W) (m : ℕ) :
    (∏ i ∈ A, (1 + ‖z i‖) ^ m) ≤ ((1 + |W|) ^ m) ^ n * ∏ i ∈ A, (1 + |(z i).re|) ^ m := by
  calc
    _ ≤ ∏ i ∈ A, ((1 + |W|) ^ m * (1 + |(z i).re|) ^ m) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
      have hh := hz i
      simp only [ite_eq_left hi] at hh
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (norm_strip hh.2) m
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg W))) (by simpa using A.card_le_univ))
        (Finset.prod_nonneg fun i _ ↦ by positivity)

/-- Uniform two-sided product estimate upstairs. The exponent depends only on
`M`. The per-coordinate constant depends on `M, s, ρ, W`, not on the map,
number or subset of punctures, or values of any of the other coordinates. -/
theorem uniform_hodge_logBox (M : Model V) :
    ∃ m : ℕ, ∀ {s ρ : ℝ}, 0 < s → s < ρ → ∀ W : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n : ℕ} (A : Finset (Fin n)) (F : Cn n → Flag M), (∀ y ∈ logBox A ρ, HAt F y) →
      ∀ z ∈ logWindow A s W, ∀ v,
        hodgeSq (F z) v ≤ (C ^ n * ∏ i ∈ A, (1 + |(z i).re|) ^ m) * hodgeSq (F (logCenter A s)) v ∧
        hodgeSq (F (logCenter A s)) v ≤ (C ^ n * ∏ i ∈ A, (1 + |(z i).re|) ^ m) * hodgeSq (F z) v := by
  obtain ⟨m,hm⟩ := uniform_hodge_logCover M
  refine ⟨m,fun {s ρ} hs hsρ W ↦ ?_⟩
  obtain ⟨K,hK,h⟩ := hm hs hsρ
  refine ⟨K * (1 + |W|) ^ m,
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg W))),
    fun {n} A F hf z hz v ↦ ?_⟩
  refine compare_enlarge (hodgeSq_nonneg ..) (hodgeSq_nonneg ..) ?_
    (h A F hf z (logWindow_subbox hz) v)
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (window_product hz m) (pow_nonneg (zero_le_one.trans hK) _)

/-- Switch to a fixed norm at just one flag, using its genuine Hilbert realization. -/
private theorem norm_at_center (Q : Flag M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ v, hodgeSq Q v ≤ B * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ B * hodgeSq Q v := by
  obtain ⟨e,he⟩ := exists_hodge_coordinates Q rfl
  let f := e.toContinuousLinearEquiv.toContinuousLinearMap
  let g := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have eq (v : V) : ‖f v‖ ^ 2 = hodgeSq Q v := by
    change ‖e v‖ ^ 2 = _
    rw [he,hodgeNorm_sq]
  refine ⟨max 1 (max (‖f‖ ^ 2) (‖g‖ ^ 2)),le_max_left ..,fun v ↦ ?_⟩
  rw [← eq]
  have hf := pow_le_pow_left₀ (norm_nonneg _) (f.le_opNorm v) 2
  have hg := pow_le_pow_left₀ (norm_nonneg _) (g.le_opNorm (f v)) 2
  rw [mul_pow] at hf
  rw [show g (f v) = v from e.symm_apply_apply v,mul_pow] at hg
  exact ⟨hf.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (sq_nonneg _)),
    hg.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (sq_nonneg _))⟩

/-- A fixed background norm on the logarithmic cover. Winding is unrestricted;
the cost is polynomial in the full complex logarithmic parameters. -/
theorem hodgeSq_logCover {F : Cn n → Flag M} (hf : ∀ y ∈ logBox A ρ, HAt F y) :
    ∃ m : ℕ, ∀ s : ℝ, 0 < s → s < ρ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ z ∈ logSubbox A s, ∀ v,
        hodgeSq (F z) v ≤ (C * ∏ i ∈ A, (1 + ‖z i‖) ^ m) * ‖v‖ ^ 2 ∧
        ‖v‖ ^ 2 ≤ (C * ∏ i ∈ A, (1 + ‖z i‖) ^ m) * hodgeSq (F z) v := by
  obtain ⟨m,hm⟩ := uniform_hodge_logCover M
  refine ⟨m,fun s hs hsρ ↦ ?_⟩
  obtain ⟨K,hK,h⟩ := hm hs hsρ
  obtain ⟨B,hB,hb⟩ := norm_at_center (F (logCenter A s))
  refine ⟨K ^ n * B,one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) hB,fun z hz v ↦ ?_⟩
  have hp : 0 ≤ K ^ n * ∏ i ∈ A, (1 + ‖z i‖) ^ m :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hK) _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  rw [mul_right_comm (K ^ n) B]
  exact compare_mul hp (zero_le_one.trans hB) (h A F hf z hz v) (hb v)

/-- A fixed background norm on the logarithmic cover. The same exponent
works for all strip widths and for every smaller radius. -/
theorem hodgeSq_logBox {F : Cn n → Flag M} (hf : ∀ y ∈ logBox A ρ, HAt F y) :
    ∃ m : ℕ, ∀ s : ℝ, 0 < s → s < ρ → ∀ W : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ z ∈ logWindow A s W, ∀ v,
        hodgeSq (F z) v ≤ (C * ∏ i ∈ A, (1 + |(z i).re|) ^ m) * ‖v‖ ^ 2 ∧
        ‖v‖ ^ 2 ≤ (C * ∏ i ∈ A, (1 + |(z i).re|) ^ m) * hodgeSq (F z) v := by
  obtain ⟨m,hm⟩ := hodgeSq_logCover hf
  refine ⟨m,fun s hs hsρ W ↦ ?_⟩
  obtain ⟨K,hK,h⟩ := hm s hs hsρ
  refine ⟨K * ((1 + |W|) ^ m) ^ n,one_le_mul_of_one_le_of_one_le hK
    (one_le_pow₀ (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg W)))),fun z hz v ↦ ?_⟩
  refine compare_enlarge (hodgeSq_nonneg ..) (sq_nonneg _) ?_ (h z (logWindow_subbox hz) v)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (window_product hz m) (zero_le_one.trans hK)

/-- Downstairs on the principal branch, only punctured coordinates contribute
logarithms. The assertion includes faces where just some of them tend to zero. -/
theorem hodgeSq_snc_bound {F : Cn n → Flag M} (hf : ∀ y ∈ logBox A ρ, HAt F y)
    (hs : 0 < s) (hsρ : s < ρ) :
    ∃ (m : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ t ∈ sncSubbox A s, ∀ v,
      hodgeSq (F (logBranch A t)) v ≤ (C * ∏ i ∈ A, (1 + |Real.log ‖t i‖|) ^ m) * ‖v‖ ^ 2 ∧
      ‖v‖ ^ 2 ≤ (C * ∏ i ∈ A, (1 + |Real.log ‖t i‖|) ^ m) * hodgeSq (F (logBranch A t)) v := by
  obtain ⟨m,hm⟩ := hodgeSq_logBox hf
  obtain ⟨C,hC,h⟩ := hm s hs hsρ Real.pi
  refine ⟨m,C,hC,fun t ht v ↦ ?_⟩
  have he : ∏ i ∈ A, (1 + |(logBranch A t i).re|) ^ m = ∏ i ∈ A, (1 + |Real.log ‖t i‖|) ^ m := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [logBranch,hi,Complex.log_re]
  rw [← he]
  exact h _ (logBranch_window ht) v

private theorem length_of_square {x y K : ℝ} (hk : 1 ≤ K) (hy : 0 ≤ y) (h : x ^ 2 ≤ K * y ^ 2) :
    x ≤ K * y := by
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans hk) hy)
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide : 2 ≠ (0:ℕ))) (sq_nonneg _))

/-- A single control function is slow for the product equation on any filter
inside a smaller box. No coordinatewise limit or common rate is required. -/
theorem exists_snc_slow_bound {F : Cn n → Flag M} (hf : ∀ y ∈ logBox A ρ, HAt F y)
    (hs : 0 < s) (hsρ : s < ρ) :
    ∃ K : Cn n → ℝ, (∀ t, 1 ≤ K t) ∧
      (∀ t ∈ sncSubbox A s, ∀ v, hodgeNorm (F (logBranch A t)) v ≤ K t * ‖v‖ ∧
        ‖v‖ ≤ K t * hodgeNorm (F (logBranch A t)) v) ∧
      ∀ {X : Type*} {l : Filter X} {p : X → Cn n}, (∀ᶠ x in l, p x ∈ sncSubbox A s) →
        Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (K ∘ p) := by
  obtain ⟨m,C,hC,h⟩ := hodgeSq_snc_bound hf hs hsρ
  let K (t : Cn n) := C * ∏ i ∈ A, (1 + |Real.log ‖t i‖|) ^ m
  have hk (t) : 1 ≤ K t := by
    refine one_le_mul_of_one_le_of_one_le hC ?_
    refine (Finset.prod_const_one (s := A) (M := ℝ)).symm.le.trans ?_
    exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦
      one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨K,hk,?_,?_⟩
  · intro t ht v
    constructor
    · apply length_of_square (hk t) (norm_nonneg v)
      rw [hodgeNorm_sq]; exact (h t ht v).1
    · apply length_of_square (hk t) (show 0 ≤ hodgeNorm _ v from Real.sqrt_nonneg _)
      rw [hodgeNorm_sq]; exact (h t ht v).2
  · intro X l p hp
    have hr (i : ↥A) : ∀ᶠ x in l, 0 < ‖p x i.val‖ ∧ ‖p x i.val‖ ≤ s :=
      hp.mono fun x hx ↦ ⟨norm_pos_iff.mpr ((hx i.val).2 i.property),(hx i.val).1⟩
    have eq (f : Fin n → ℝ) : ∏ i ∈ A, f i = ∏ i : ↥A, f i.val :=
      Finset.prod_subtype A (fun _ ↦ Iff.rfl) f
    simp only [eq]
    refine Deng.Slow.of_log_prod_bound (r := fun (i : ↥A) x ↦ ‖p x i.val‖)
      (R := fun _ ↦ s) (fun _ ↦ (m : ℝ)) hr (zero_lt_one.trans_le hC) ?_
    exact Eventually.of_forall fun x ↦ by simp only [Function.comp_apply,K,eq,Real.rpow_natCast,le_refl]

/-- The Hodge metric does not change zero weight for a single product equation.
This also applies to an empty divisor, with the empty product equal to one. -/
theorem slow_snc_hodgeNorm_iff {F : Cn n → Flag M} (hf : ∀ y ∈ logBox A ρ, HAt F y)
    (hs : 0 < s) (hsρ : s < ρ) {X : Type*} {l : Filter X} {p : X → Cn n}
    (hp : ∀ᶠ x in l, p x ∈ sncSubbox A s) (v : X → V) :
    Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (fun x ↦ hodgeNorm (F (logBranch A (p x))) (v x)) ↔
      Deng.Slow l (fun x ↦ ∏ i ∈ A, ‖p x i‖) (norm ∘ v) := by
  obtain ⟨K,hk,h,hK⟩ := exists_snc_slow_bound hf hs hsρ
  have hr : ∀ᶠ x in l, 0 < ∏ i ∈ A, ‖p x i‖ := hp.mono fun _ hx ↦
    Finset.prod_pos fun i hi ↦ norm_pos_iff.mpr ((hx i).2 hi)
  have hn : ∀ᶠ x in l, 0 ≤ (K ∘ p) x := Eventually.of_forall fun _ ↦ zero_le_one.trans (hk _)
  constructor
  · intro hv
    exact ((hK hp).mul hv hr hn (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)).mono
      (hp.mono fun x hx ↦ (h _ hx (v x)).2)
  · intro hv
    exact ((hK hp).mul hv hr hn (Eventually.of_forall fun _ ↦ norm_nonneg _)).mono
      (hp.mono fun x hx ↦ (h _ hx (v x)).1)

end Higgs.Plucker

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection LogPullback

namespace PolyDisc

/-- Indices of the normal (as opposed to tangential) coordinates in an SNC chart. -/
def normalAxes (n d : ℕ) : Finset (Fin (n + d)) := Finset.univ.image (Fin.castAdd d)

theorem sncBox_open {k : ℕ} (A : Finset (Fin k)) {ρ : ℝ} : IsOpen (sncBox A ρ) := by
  simp only [sncBox,Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  by_cases hi : i ∈ A
  · simp only [hi,true_implies]
    exact (isOpen_lt (continuous_apply i).norm continuous_const).inter
      (isOpen_ne_fun (continuous_apply i) continuous_const)
  · simp only [hi,false_implies,and_true]
    exact isOpen_lt (continuous_apply i).norm continuous_const

/-- Split off the normal coordinates and translate the tangential ones.
Keeping the entire inverse chart, not just a normal slice, lets the latter
vary independently up to the outer circles of any smaller box. -/
private def splitChart (n : ℕ) {d : ℕ} (b : Cn d) :
    OAI.NumberTheory.Transcendence.Analytic.Chart (Cn (n + d)) (Cn n × Cn d) := by
  let f (t : Cn (n + d)) : Cn n × Cn d :=
    (fun i ↦ t (i.castAdd d),fun i ↦ t (i.natAdd n) + b i)
  let g (q : Cn n × Cn d) : Cn (n + d) := Fin.append q.1 (fun i ↦ q.2 i - b i)
  have hf (x) : HolAt f x := by
    apply RegAt.prodMk
    · exact regAt_pi.mpr fun i ↦ regAt_apply (i.castAdd d)
    · exact regAt_pi.mpr fun i ↦ (regAt_apply (i.natAdd n)).add regAt_const
  have hg (x) : HolAt g x := by
    apply regAt_pi.mpr
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [g,Fin.append_left]
      exact (regAt_apply i).comp regAt_fst
    | right i =>
      simp only [g,Fin.append_right]
      exact ((regAt_apply i).comp regAt_snd).sub regAt_const
  refine { toFun := f, invFun := g, source := Set.univ, target := Set.univ
           map_source' := fun _ _ ↦ trivial, map_target' := fun _ _ ↦ trivial
           left_inv' := ?_, right_inv' := ?_
           continuousOn_toFun := fun x _ ↦ (hf x).continuousAt.continuousWithinAt
           continuousOn_invFun := fun x _ ↦ (hg x).continuousAt.continuousWithinAt
           open_source := isOpen_univ, open_target := isOpen_univ
           regOn := fun x _ ↦ hf x, regOn_symm := fun x _ ↦ hg x }
  · intro t _
    simp only [g,f,add_sub_cancel_right,Fin.append_castAdd_natAdd]
  · intro q _
    ext i <;> simp [f,g,Fin.append_left,Fin.append_right]

/-- Full-dimensional SNC coordinates from the actual divisor and open immersion.
The first `n` coordinates are the local defining equations at `y`. The open
part is exactly the mixed box, on which the inverse lifts holomorphically. -/
theorem exists_snc_plot {Z O : SchFT ℂ} (j : O ⟶ Z) [IsOpenImmersion j.hom]
    {ι : Type} {D : ι → Z.X.IdealSheafData} {y : Z.ratPt}
    (hs : Z.π.SNCAt y.val.support D)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    {n : ℕ} (a : Fin n ≃ Scheme.Hom.active y.val.support D) :
    ∃ (d : ℕ) (ρ : ℝ) (_ : 0 < ρ)
        (c : OAI.NumberTheory.Transcendence.Analytic.Chart (Cn (n + d)) Z.ratPt)
        (w : Fin n → Z.X.Raw) (φ : Cn (n + d) → O.ratPt),
      interiorBox (n + d) ρ ⊆ c.source ∧ c 0 = y ∧
      (∀ i, Z.X.RegAt y.val.support (w i) ∧
        (D (a i)).stalk y.val.support = Ideal.span {w i y.val.support}) ∧
      (∀ t ∈ interiorBox (n + d) ρ, ∀ i, (c t).val.eval (w i) = t (i.castAdd d)) ∧
      (∀ t ∈ interiorBox (n + d) ρ,
        (c t).val.support ∈ Set.range j.hom ↔ t ∈ sncBox (normalAxes n d) ρ) ∧
      HolOn φ (sncBox (normalAxes n d) ρ) ∧ Set.EqOn (j.pt ∘ φ) c (sncBox (normalAxes n d) ρ) := by
  obtain ⟨w,d,e,hx,hz,hw,heq,hcomp⟩ := Arc.snc_coordinates y hs he a
  obtain ⟨u,hu,hl,_,_⟩ := Arc.punctured_inverse j rfl y e hx hz hcomp
  let f := splitChart n (e y).2
  let c := f.trans e.symm
  have h0 : f 0 = e y := by
    refine Prod.ext hz.symm ?_
    change (fun i ↦ (0 : Cn (n+d)) (i.natAdd n) + (e y).2 i) = _
    simp
  have hc0 : 0 ∈ c.source := ⟨trivial,show f 0 ∈ e.target by rw [h0]; exact e.map_source hx⟩
  obtain ⟨ρ,hρ,hr⟩ := Metric.mem_nhds_iff.mp (c.open_source.mem_nhds hc0)
  have hsub : interiorBox (n + d) ρ ⊆ c.source := fun t ht ↦
    hr (mem_ball_zero_iff.mpr ((pi_norm_lt_iff hρ).mpr ht))
  have htgt (t) (ht : t ∈ interiorBox (n + d) ρ) : f t ∈ e.target := (hsub ht).2
  have hin (t) (ht : t ∈ sncBox (normalAxes n d) ρ) : f t ∈ Arc.normalLocus e :=
    ⟨htgt t (fun i ↦ (ht i).1),fun i ↦ (ht (i.castAdd d)).2
      (Finset.mem_image_of_mem (Fin.castAdd d) (Finset.mem_univ i))⟩
  let φ := u ∘ f
  have hc : ContinuousOn φ (sncBox (normalAxes n d) ρ) :=
    hu.comp (fun z _ ↦ (f.regAt (x := z) trivial).continuousAt.continuousWithinAt) (fun z h ↦ hin z h)
  refine ⟨d,ρ,hρ,c,w,φ,hsub,?_,hw,?_,?_,?_,fun z h ↦ hl _ (hin z h)⟩
  · change e.symm (f 0) = y
    rw [h0,e.left_inv hx]
  · intro t ht i
    rw [← heq]
    change (e (e.symm (f t))).1 i = _
    rw [e.right_inv (htgt t ht)]
    rfl
  · intro t ht
    have hi := hcomp _ (e.map_target (htgt t ht))
    rw [Set.notMem_compl_iff,e.right_inv (htgt t ht)] at hi
    refine hi.trans ⟨?_,fun h i ↦ (hin t h).2 i⟩
    intro h i
    refine ⟨ht i,?_⟩
    intro hi'
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi'
    exact h k
  · intro z h
    obtain ⟨k,hk,he',_⟩ := (j.holIsoAt_pt (φ z)).exists_chart_subset Filter.univ_mem
    have ht : c z ∈ k.target := by
      change e.symm (f z) ∈ k.target
      rw [← hl _ (hin z h),← he']
      exact k.map_source hk
    apply ((k.symm_regAt ht).comp (c.regAt (hsub (fun i ↦ (h i).1)))).congr
    have ho := sncBox_open (normalAxes n d) (ρ := ρ)
    filter_upwards [ho.eventually_mem h,
      (ho.continuousOn_iff.mp hc h).eventually (k.open_source.eventually_mem hk)] with v hv hv'
    change k.symm (e.symm (f v)) = φ v
    rw [← hl _ (hin v hv),← he']
    exact k.left_inv hv'

/-- The product of the normal equations generates the actual reduced ideal.
All non-active stalks are units; the tangential coordinates do not enter. -/
theorem normal_equation {Z : SchFT ℂ} {E : Set Z.X} {ι : Type} [Fintype ι]
    {D : ι → Z.X.IdealSheafData} {y : Z.ratPt} (hs : Z.π.SNC D)
    (he : ∀ z, z ∈ E ↔ ∃ i, z ∈ (D i).support)
    {n : ℕ} (a : Fin n ≃ Scheme.Hom.active y.val.support D) {w : Fin n → Z.X.Raw}
    (hw : ∀ i, Z.X.RegAt y.val.support (w i) ∧
      (D (a i)).stalk y.val.support = Ideal.span {w i y.val.support}) :
    ∃ e : Deng.Equation E y, e.a = ∏ i, w i ∧ ∀ z, e.radius z = ∏ i, ‖z.val.eval (w i)‖ := by
  classical
  let ι' : Fin n ↪ ι := a.toEmbedding.trans (Function.Embedding.subtype _)
  have hr : Z.X.RegAt y.val.support (∏ i, w i) :=
    (Z.X.regAtSubring y.val.support).prod_mem fun i _ ↦ (hw i).1
  have hg : (boundaryIdeal E).stalk y.val.support = Ideal.span {(∏ i, w i) y.val.support} := by
    rw [boundaryIdeal_eq_prod hs he,Scheme.IdealSheafData.stalk_prod,Finset.prod_apply]
    have hp : ∏ i ∈ Finset.univ.map ι', (D i).stalk y.val.support =
        ∏ i, (D i).stalk y.val.support := by
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [Ideal.one_eq_top]
      by_contra h
      have hmem : y.val.support ∈ (D i).support :=
        (D i).mem_support_iff_stalk_ne_top.mpr h
      obtain ⟨j,hj⟩ := a.surjective ⟨i,hmem⟩
      exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val hj⟩)
    rw [← hp,Finset.prod_map,← Ideal.prod_span_singleton]
    exact Finset.prod_congr rfl fun i _ ↦ (hw i).2
  refine ⟨⟨_,hr,hg⟩,rfl,fun z ↦ ?_⟩
  change ‖z.val.eval (∏ i, w i)‖ = _
  rw [map_prod,norm_prod]

theorem prod_normalAxes {n d : ℕ} (g : Fin (n + d) → ℝ) :
    ∏ i ∈ normalAxes n d, g i = ∏ i : Fin n, g (i.castAdd d) :=
  Finset.prod_image (Fin.castAdd_injective n d).injOn

/-- A smaller mixed box catches the *whole* punctured neighbourhood, not just
arcs transverse to the boundary. -/
private theorem eventually_snc_inverse {Z : SchFT ℂ} {E : Set Z.X} {p : Z.ratPt}
    {k : ℕ} {A : Finset (Fin k)} {ρ s : ℝ}
    {c : OAI.NumberTheory.Transcendence.Analytic.Chart (Cn k) Z.ratPt}
    (hc : interiorBox k ρ ⊆ c.source) (h₀ : c 0 = p)
    (hoff : ∀ t ∈ interiorBox k ρ, (c t).val.support ∉ E ↔ t ∈ sncBox A ρ)
    (hs : 0 < s) (hsρ : s < ρ) :
    ∀ᶠ y in Deng.away E p, c (c.symm y) = y ∧ c.symm y ∈ sncBox A ρ ∧
      c.symm y ∈ sncSubbox A s := by
  have h0 : (0 : Cn k) ∈ c.source := hc (fun i ↦ by simpa using hs.trans hsρ)
  have hp : p ∈ c.target := h₀ ▸ c.map_source h0
  have hi : c.symm p = 0 := by rw [← h₀,c.left_inv h0]
  have hn : interiorBox k s ∈ 𝓝 (c.symm p) :=
    open_interiorBox.mem_nhds (by rw [hi]; exact fun i ↦ by simpa using hs)
  have ht : Tendsto c.symm (Deng.away E p) (𝓝 (c.symm p)) :=
    (c.symm_regAt hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds hp),
    ht hn,self_mem_nhdsWithin] with y hy hys hyE
  have he := c.right_inv hy
  have hb := (hoff (c.symm y) (fun i ↦ (hys i).trans hsρ)).mp (by rw [he]; exact hyE)
  exact ⟨he,hb,fun i ↦ ⟨(hys i).le,(hb i).2⟩⟩

end PolyDisc

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate PolyDisc
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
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
    {n : ℕ} {A : Finset (Fin n)} {ρ : ℝ} {φ : Cn n → P.O.ratPt}

/-- Lift a mixed punctured plot over the full product of half-planes and
ordinary discs. The given marking at any point determines a fixed polarized
model; there is no hypothesis on the actions of the coordinate loops. -/
theorem exists_logBox_marking (hp : HolOn φ (sncBox A ρ)) (hρ : 0 < ρ)
    {z₀ : Cn n} (hz₀ : z₀ ∈ logBox A ρ) (u : r.v ⁻¹' {φ (logProjection A z₀)}) :
    ∃ (σ : Cn n → r.V) (q : Cn n → Flag (r.markedModel h a u.val)),
      ContinuousOn σ (logBox A ρ) ∧ σ z₀ = u.val ∧
        ∀ z ∈ logBox A ρ, r.v (σ z) = φ (logProjection A z) ∧
          (q z).fil = r.markedFil h a (σ z) ∧ HAt q z := by
  classical
  let U := logBox A ρ
  have ho : IsOpen U := logBox_open A
  have cv : Convex ℝ U := logBox_convex A
  have hp' (z : Cn n) (hz : z ∈ U) : HolAt (φ ∘ logProjection A) z :=
    (hp (logProjection_mem hρ hz)).comp (holAt_of_analyticAt (logProjection_analytic A z))
  have hc : ContinuousOn (φ ∘ logProjection A) U := fun z hz ↦ (hp' z hz).continuousAt.continuousWithinAt
  let : ContractibleSpace U := cv.contractibleSpace ⟨z₀,hz₀⟩
  let : LocallyPathConnectedSpace U := cv.locallyPathConnectedSpace
  let d : C(↥U,P.O.ratPt) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨l,⟨hl₀,hl⟩,_⟩ := r.hv.existsUnique_continuousMap_lifts d ⟨z₀,hz₀⟩ u.val u.property
  let σ : Cn n → r.V := Function.extend Subtype.val l (fun _ ↦ u.val)
  have eq (z : U) : σ z.val = l z := Subtype.val_injective.extend_apply _ _ _
  have hcσ : ContinuousOn σ U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show U.domRestrict σ = ⇑l from funext eq]
    exact l.continuous
  have hb : σ z₀ = u.val := (eq ⟨z₀,hz₀⟩).trans hl₀
  have he (z : Cn n) (hz : z ∈ U) : r.v (σ z) = φ (logProjection A z) :=
    (congrArg r.v (eq ⟨z,hz⟩)).trans (congrFun hl ⟨z,hz⟩)
  have hy (z : Cn n) (hz : z ∈ U) : r.markedPairing b u.val = r.markedPairing b (σ z) := by
    rw [← hb]
    exact ((r.markedPairing_flat h).comp_continuous
      (continuousOn_iff_continuous_domRestrict.mp hcσ)).apply_eq_of_preconnectedSpace ⟨z₀,hz₀⟩ ⟨z,hz⟩
  let q : Cn n → Flag (r.markedModel h a u.val) := fun z ↦
    if hz : z ∈ U then ⟨_,r.marked_positive h a (hy z hz)⟩
    else ⟨_,r.marked_positive h a rfl⟩
  have hq (z : Cn n) (hz : z ∈ U) : (q z).fil = r.markedFil h a (σ z) := by
    simp only [q,dite_eq_left hz]
  refine ⟨σ,q,hcσ,hb,fun z hz ↦ ⟨he z hz,hq z hz,?_⟩⟩
  have hd : HolAt (r.v ∘ σ) z := (hp' z hz).congr
    ((ho.eventually_mem hz).mono fun w hw ↦ (he w hw).symm)
  exact (r.marked_horizontal_plot h a (ho.continuousOn_iff.mp hcσ hz) hd).congr
    ((ho.eventually_mem hz).mono fun w hw ↦ (hq w hw).symm)

/-- A holomorphic plot in the selected patch gives an actual marking and a
single horizontal flag map on the entire mixed logarithmic cover. Neither a
lift, a base fibre element, nor a monodromy condition is assumed. -/
theorem exists_polydisc_hodge_growth (hp : HolOn φ (sncBox A ρ)) (hρ : 0 < ρ) :
    let z₀ := logCenter A (ρ / 2)
    let a₀ := (finBasis ℂ (chartSpace G b F.A F.q F.i₀)).equivFun.symm.trans
      (identify F.i₀ F.C b r.b)
    ∃ (u : r.v ⁻¹' {φ (logProjection A z₀)}) (σ : Cn n → r.V)
        (q : Cn n → Flag (r.markedModel h a₀ u.val)),
      ContinuousOn σ (logBox A ρ) ∧ σ z₀ = u.val ∧
      (∀ z ∈ logBox A ρ, r.v (σ z) = φ (logProjection A z) ∧
        (q z).fil = r.markedFil h a₀ (σ z) ∧ HAt q z) ∧
      (∀ t ∈ sncBox A ρ, r.v (σ (logBranch A t)) = φ t ∧
        (q (logBranch A t)).fil = r.markedFil h a₀ (σ (logBranch A t))) ∧
      (∃ m : ℕ, ∀ s : ℝ, 0 < s → s < ρ → ∃ C : ℝ, 1 ≤ C ∧
        ∀ z ∈ logSubbox A s, ∀ v,
          hodgeSq (q z) v ≤ (C * ∏ i ∈ A, (1 + ‖z i‖) ^ m) * ‖v‖ ^ 2 ∧
          ‖v‖ ^ 2 ≤ (C * ∏ i ∈ A, (1 + ‖z i‖) ^ m) * hodgeSq (q z) v) ∧
      (∃ m : ℕ, ∀ s : ℝ, 0 < s → s < ρ → ∀ W : ℝ, ∃ C : ℝ, 1 ≤ C ∧
        ∀ z ∈ logWindow A s W, ∀ v,
          hodgeSq (q z) v ≤ (C * ∏ i ∈ A, (1 + |(z i).re|) ^ m) * ‖v‖ ^ 2 ∧
          ‖v‖ ^ 2 ≤ (C * ∏ i ∈ A, (1 + |(z i).re|) ^ m) * hodgeSq (q z) v) ∧
      ∀ s : ℝ, 0 < s → s < ρ → ∃ (m : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ t ∈ sncSubbox A s, ∀ v,
        hodgeSq (q (logBranch A t)) v ≤ (C * ∏ i ∈ A, (1 + |Real.log ‖t i‖|) ^ m) * ‖v‖ ^ 2 ∧
        ‖v‖ ^ 2 ≤ (C * ∏ i ∈ A, (1 + |Real.log ‖t i‖|) ^ m) * hodgeSq (q (logBranch A t)) v := by
  intro z₀ a₀
  obtain ⟨x,hx⟩ := F.B.onto (φ (logProjection A z₀))
  obtain ⟨y,hy⟩ := F.C.surj (F.B.obj x)
  let w := (r.comparison.fiber x).symm ⟨y,hy⟩
  let u : r.v ⁻¹' {φ (logProjection A z₀)} :=
    ⟨w.val,(show r.v w.val = F.B.base x from w.property).trans hx⟩
  have hz₀ : z₀ ∈ logBox A ρ := logCenter_mem A (half_pos hρ) (half_lt_self hρ)
  obtain ⟨σ,q,hσ,hb,hq⟩ := r.exists_logBox_marking h a₀ hp hρ hz₀ u
  have hf : ∀ z ∈ logBox A ρ, HAt q z := fun z hz ↦ (hq z hz).2.2
  refine ⟨u,σ,q,hσ,hb,hq,?_,hodgeSq_logCover hf,hodgeSq_logBox hf,
    fun s hs hsρ ↦ hodgeSq_snc_bound hf hs hsρ⟩
  intro t ht
  have hq' := hq _ (logBranch_mem ht)
  exact ⟨by rw [hq'.1,logProjection_branch ht],hq'.2.1⟩

private theorem slow_radius_congr {X : Type*} {l : Filter X} {f g : X → ℝ}
    (he : f =ᶠ[l] g) (a : X → ℝ) : Deng.Slow l f a ↔ Deng.Slow l g a := by
  unfold Deng.Slow
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ eventually_congr (he.mono fun x hx ↦ by rw [hx])

variable {Y U : SchFT ℂ} {j : P.O ⟶ Y}
    {π : U ⟶ P.O} {m₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m₀)
    {p : D.Z.ratPt} (ι : Fin n ≃ Scheme.Hom.active p.val.support D.boundary.J)

/-- On the actual resolved sheet, at any point and in any ordering of the
active branches, construct the full chart, its open inverse, a single marking
on its log cover, and the two-sided metric bounds. On the principal branch
the bound is in the original local equations. Zero weight is unchanged for
*any* generator of the full reduced boundary, even after parametrization.
No triviality of inertia or extension of the marking downstairs is assumed. -/
theorem exists_resolved_hodge_growth :
    let E := (Set.range D.w.hom)ᶜ
    let a₀ := (finBasis ℂ (chartSpace G b F.A F.q F.i₀)).equivFun.symm.trans
      (identify F.i₀ F.C b r.b)
    ∃ (d : ℕ) (ρ : ℝ) (_ : 0 < ρ)
        (c : OAI.NumberTheory.Transcendence.Analytic.Chart (Cn (n + d)) D.Z.ratPt)
        (w : Fin n → D.Z.X.Raw) (φ : Cn (n + d) → D.C.ratPt) (e : Deng.Equation E p),
      let N := normalAxes n d
      let g := (D.v ≫ π).pt ∘ φ
      let z₀ := logCenter N (ρ / 2)
      ∃ (u : r.v ⁻¹' {g (logProjection N z₀)}) (σ : Cn (n + d) → r.V)
          (q : Cn (n + d) → Flag (r.markedModel h a₀ u.val)),
        interiorBox (n + d) ρ ⊆ c.source ∧ c 0 = p ∧ e.a = ∏ i, w i ∧
        (∀ i, D.Z.X.RegAt p.val.support (w i) ∧
          (D.boundary.J (ι i)).stalk p.val.support = Ideal.span {w i p.val.support}) ∧
        (∀ t ∈ interiorBox (n + d) ρ, ∀ i, (c t).val.eval (w i) = t (i.castAdd d)) ∧
        (∀ t ∈ interiorBox (n + d) ρ, (c t).val.support ∉ E ↔ t ∈ sncBox N ρ) ∧
        HolOn φ (sncBox N ρ) ∧ Set.EqOn (D.w.pt ∘ φ) c (sncBox N ρ) ∧
        ContinuousOn σ (logBox N ρ) ∧ σ z₀ = u.val ∧
        (∀ z ∈ logBox N ρ, r.v (σ z) = g (logProjection N z) ∧
          (q z).fil = r.markedFil h a₀ (σ z) ∧ HAt q z) ∧
        (∃ m : ℕ, ∀ s : ℝ, 0 < s → s < ρ → ∃ C : ℝ, 1 ≤ C ∧
          ∀ z ∈ logSubbox N s, ∀ v,
            let K := C * ∏ i : Fin n, (1 + ‖z (i.castAdd d)‖) ^ m
            hodgeSq (q z) v ≤ K * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ K * hodgeSq (q z) v) ∧
        (∃ (m : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ᶠ y in Deng.away E p,
          let t := c.symm y
          let z := logBranch N t
          let K := C * ∏ i, (1 + |Real.log ‖y.val.eval (w i)‖|) ^ m
          D.w.pt (φ t) = y ∧ r.v (σ z) = g t ∧ (q z).fil = r.markedFil h a₀ (σ z) ∧
          ∀ v, hodgeSq (q z) v ≤ K * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ K * hodgeSq (q z) v) ∧
        ∀ {X : Type*} {l : Filter X} {x : X → D.Z.ratPt}, Tendsto x l (Deng.away E p) →
          ∀ (e' : Deng.Equation E p) (v : X → Cn (finrank ℂ (chartSpace G b F.A F.q F.i₀))),
          Deng.Slow l (e'.radius ∘ x)
            (fun t ↦ hodgeNorm (q (logBranch N (c.symm (x t)))) (v t)) ↔
          Deng.Slow l (e'.radius ∘ x) (norm ∘ v) := by
  intro E a₀
  have := D.inc
  have hsnc : D.Z.π.SNC D.boundary.J := D.μ.over ▸ D.boundary.hs
  have hsup (z : D.Z.X) : z ∈ E ↔ ∃ i, z ∈ (D.boundary.J i).support := by
    unfold E
    rw [← complement_of_square D.square]
    exact D.boundary.support z
  obtain ⟨d,ρ,hρ,c,w,φ,hc,h₀,hw,heq,hoff,hφ,hcφ⟩ :=
    exists_snc_plot D.w (hsnc.sncAt _) hsup ι
  obtain ⟨e,he,her⟩ := normal_equation hsnc hsup ι hw
  refine ⟨d,ρ,hρ,c,w,φ,e,?_⟩
  intro N g z₀
  have hg : HolOn g (sncBox N ρ) := fun _ ht ↦ ((D.v ≫ π).regAt_pt _).comp (hφ ht)
  obtain ⟨u,σ,q,hσ,hb,hq,hbr,hcov,_,hmain⟩ := r.exists_polydisc_hodge_growth h hg hρ
  have hiff (t) (ht : t ∈ interiorBox (n + d) ρ) : (c t).val.support ∉ E ↔ t ∈ sncBox N ρ :=
    Set.notMem_compl_iff.trans (hoff t ht)
  have hinv := eventually_snc_inverse hc h₀ hiff (half_pos hρ) (half_lt_self hρ)
  have hcoord : ∀ᶠ y in Deng.away E p, ∀ i, y.val.eval (w i) = c.symm y (i.castAdd d) := by
    filter_upwards [hinv] with y hy i
    exact (congrArg (fun z : D.Z.ratPt ↦ z.val.eval (w i)) hy.1.symm).trans
      (heq _ (fun j ↦ (hy.2.1 j).1) i)
  refine ⟨u,σ,q,hc,h₀,he,hw,heq,hiff,hφ,hcφ,hσ,hb,hq,?_,?_,?_⟩
  · obtain ⟨m,hm⟩ := hcov
    refine ⟨m,fun s hs hsρ ↦ ?_⟩
    obtain ⟨C,hC,hb'⟩ := hm s hs hsρ
    refine ⟨C,hC,fun z hz v ↦ ?_⟩
    simpa only [N,prod_normalAxes] using hb' z hz v
  · obtain ⟨m,C,hC,hb'⟩ := hmain _ (half_pos hρ) (half_lt_self hρ)
    refine ⟨m,C,hC,?_⟩
    filter_upwards [hinv,hcoord] with y hy hw'
    have hx := hbr _ hy.2.1
    refine ⟨(hcφ hy.2.1).trans hy.1,hx.1,hx.2,fun v ↦ ?_⟩
    simpa only [N,prod_normalAxes,hw'] using hb' _ hy.2.2 v
  · intro X l x hx e' v
    have hcE : IsClosed E := D.w.hom.isOpenEmbedding.isOpen_range.isClosed_compl
    have hr : (e.radius ∘ x) =ᶠ[l] fun t ↦ ∏ i ∈ N, ‖c.symm (x t) i‖ := by
      filter_upwards [hx.eventually hcoord] with t ht
      simp only [Function.comp_apply,her,N,prod_normalAxes,ht]
    have eq (a : X → ℝ) : Deng.Slow l (e'.radius ∘ x) a ↔
        Deng.Slow l (fun t ↦ ∏ i ∈ N, ‖c.symm (x t) i‖) a :=
      (Deng.Slow.equation_iff_of_tendsto hx hcE e' e a).trans (slow_radius_congr hr a)
    have hf : ∀ z ∈ logBox N ρ, HAt q z := fun z hz ↦ (hq z hz).2.2
    exact (eq _).trans ((slow_snc_hodgeNorm_iff hf (half_pos hρ) (half_lt_self hρ)
      (p := fun t ↦ c.symm (x t)) (hx.eventually (hinv.mono fun _ hy ↦ hy.2.2)) v).trans (eq _).symm)

end SelectedFrame.Restriction
end Positive.Active
end

#print axioms Positive.Active.Higgs.Plucker.uniform_hodge_subdisc
#print axioms Positive.Active.Higgs.Plucker.uniform_hodge_halfPlane
#print axioms Positive.Active.Higgs.Plucker.uniform_hodge_strip
#print axioms Positive.Active.Higgs.Plucker.uniform_hodge_logCover
#print axioms Positive.Active.Higgs.Plucker.uniform_hodge_logBox
#print axioms Positive.Active.Higgs.Plucker.hodgeSq_logCover
#print axioms Positive.Active.Higgs.Plucker.hodgeSq_logBox
#print axioms Positive.Active.Higgs.Plucker.hodgeSq_snc_bound
#print axioms Positive.Active.Higgs.Plucker.exists_snc_slow_bound
#print axioms Positive.Active.Higgs.Plucker.slow_snc_hodgeNorm_iff
#print axioms Positive.Active.PolyDisc.logProjection_covering
#print axioms Positive.Active.PolyDisc.exists_snc_plot
#print axioms Positive.Active.PolyDisc.normal_equation
#print axioms Positive.Active.SelectedFrame.Restriction.exists_logBox_marking
#print axioms Positive.Active.SelectedFrame.Restriction.exists_polydisc_hodge_growth
#print axioms Positive.Active.SelectedFrame.Restriction.exists_resolved_hodge_growth
