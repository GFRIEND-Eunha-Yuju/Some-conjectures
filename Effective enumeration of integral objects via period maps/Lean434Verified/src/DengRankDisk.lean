import HiggsGeneralFlag

noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
namespace Higgs.Plucker.RankDisk
open Unipotent GeneralSNC

/-! # Sampling a corrected period map in a normal variable

The physical norm is frozen at the centre. Integer translates are controlled
by the metric Schwarz estimate and deck isometry. Polynomial interpolation then
controls complex displacements on a disc of radius proportional to the depth.
No choice of limiting filtration enters these estimates.
-/

section Sampling
open Polynomial
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

private def lag (d j : ℕ) := Lagrange.basis (Finset.range (d+1)) (fun i : ℕ ↦ (i : ℂ)) j

private theorem reconstruct {d : ℕ} (a b : ℂ) (c : ℕ → W) (u : ℂ) :
    ∑ j ∈ Finset.range (d+1), (lag d j).eval u •
      ∑ i ∈ Finset.range d, (a+b*j)^i • c i = ∑ i ∈ Finset.range d, (a+b*u)^i • c i := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_smul]
  let f : ℂ[X] := (C a + C b * X)^i
  have h1 : (C a + C b * X).natDegree ≤ 1 := by
    apply (natDegree_add_le ..).trans
    exact max_le (by simp) ((natDegree_mul_le ..).trans (by simp))
  have h2 : f.degree < (↑(Finset.range (d+1)).card : WithBot ℕ) := by
    apply (degree_le_natDegree).trans_lt
    rw [Finset.card_range]
    have hn : f.natDegree < d + 1 := by
      unfold f; rw [natDegree_pow]
      have hi' := Finset.mem_range.mp hi
      exact (Nat.mul_le_mul_left i h1).trans_lt (by simpa using hi'.trans (Nat.lt_succ_self d))
    exact_mod_cast hn
  have inj : Set.InjOn (fun j : ℕ ↦ (j : ℂ)) (↑(Finset.range (d+1))) := by
    intro j _ k _ eq; exact Nat.cast_injective (R := ℂ) eq
  have h := congrArg (Polynomial.eval u) (Lagrange.eq_interpolate inj h2)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h
  simp only [f, eval_pow, eval_add, eval_mul, eval_C, eval_X] at h
  congr 1
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  exact fun j _ ↦ mul_comm _ _

private theorem sample_radius (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : ℂ) (c : ℕ → W) (P : ℂ → W),
      (∀ u, P u = ∑ i ∈ Finset.range d, (a+b*u)^i • c i) →
      (∀ j : ℕ, j ≤ d → ‖P j‖ ≤ 2 * ‖P 0‖) →
      ∀ u, ‖u‖ ≤ δ → ‖P u - P 0‖ ≤ ‖P 0‖ / 8 := by
  let S (u : ℂ) := ∑ j ∈ Finset.range (d+1), ‖(lag d j).eval u - (lag d j).eval 0‖
  have hc : Continuous S := continuous_finsetSum _ fun j _ ↦
    ((lag d j).continuous.sub continuous_const).norm
  have hs : ∀ᶠ u in 𝓝 (0 : ℂ), S u < 1/16 := hc.continuousAt.eventually
    (gt_mem_nhds (by norm_num [S] : S 0 < 1/16))
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨δ,hδ,fun a b c P hp hb u hu ↦ ?_⟩
  have recP (z : ℂ) : ∑ j ∈ Finset.range (d+1), (lag d j).eval z • P j = P z := by
    simp_rw [hp]; exact reconstruct a b c z
  have e : P u - P 0 = ∑ j ∈ Finset.range (d+1),
      ((lag d j).eval u - (lag d j).eval 0) • P j := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, recP]
  have hs' : S u < 1/16 := h (by simpa using hu : u ∈ closedBall (0 : ℂ) δ)
  rw [e]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ S u * (2 * ‖P 0‖) := by
      unfold S; rw [Finset.sum_mul]; apply Finset.sum_le_sum
      intro j hj; rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        (norm_nonneg _)
    _ ≤ ‖P 0‖ / 8 := by nlinarith [mul_le_mul_of_nonneg_right hs'.le (norm_nonneg (P 0))]
end Sampling

section Window
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}

private theorem mesh (d : ℕ) {η l₀ : ℝ} (hη : 0 < η) (hl : 0 < l₀) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ R ≥ R₀, ∃ N : ℕ,
      0 < ‖(N : ℂ) * Unipotent.turn‖ ∧ R*δ ≤ l₀ * ‖(N : ℂ) * Unipotent.turn‖ ∧
      ∀ j : ℕ, j ≤ d → ‖(N : ℂ) * Unipotent.turn * j‖ ≤ R*η := by
  have ht := norm_pos_iff.mpr turn_ne
  let D := (d+1 : ℝ) * ‖Unipotent.turn‖
  have hd : 0 < D := by unfold D; positivity
  refine ⟨η / D / 2 * (l₀ * ‖Unipotent.turn‖),2 * D / η,by positivity,by positivity,?_⟩
  intro R hR
  have ha : 2 ≤ R * η / D := (le_div_iff₀ hd).mpr ((div_le_iff₀ hη).mp hR)
  let N := ⌊R * η / D⌋₊
  have hlo : R * η / D / 2 ≤ N := by
    have hn : R * η / D < ↑N + 1 := Nat.lt_floor_add_one _
    linarith
  have hhi : (N : ℝ) * D ≤ R * η := (le_div_iff₀ hd).mp (Nat.floor_le (by linarith))
  have hn : 0 < (N : ℝ) := by linarith
  refine ⟨N,?_,?_,?_⟩
  · rw [norm_mul, Complex.norm_natCast]; positivity
  · rw [norm_mul, Complex.norm_natCast]
    convert mul_le_mul_of_nonneg_right hlo (mul_pos hl ht).le using 1 <;> ring
  · intro j hj
    rw [norm_mul,norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hj' : (j : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hj
    exact (mul_le_mul_of_nonneg_left hj' (mul_pos hn ht).le).trans (by
      unfold D at hhi; linarith)

/-- From a horizontal half-plane and scalar deck periodicity of the length
of a polynomial vector, bound its *vector* variation in the fixed Hodge norm.
The constants depend only on the model and the degree cutoff. -/
theorem polynomial_window (M : Model V) (d : ℕ) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ (c : ℝ) (F : ℂ → Flag M),
      (∀ z : ℂ, c < z.re → HAt F z) → ∀ (g : ℂ → V) (v : ℕ → V),
      (∀ z, g z = ∑ i ∈ Finset.range d, (z/Unipotent.turn)^i • v i) →
      (∀ z : ℂ, c < z.re → hodgeNorm (F (z+Unipotent.turn)) (g (z+Unipotent.turn)) = hodgeNorm (F z) (g z)) →
      ∀ x : ℂ, R₀ ≤ (x.re-c)/2 → ∀ w, dist w x ≤ (x.re-c)/2 * δ →
        hodgeNorm (F x) (g w - g x) ≤ hodgeNorm (F x) (g x) / 8 := by
  obtain ⟨η,hη,hs⟩ := uniform_hodge_radius M
  obtain ⟨l,hl,hp⟩ := sample_radius (W := EuclideanSpace ℂ (Fin (finrank ℂ V))) d
  obtain ⟨δ,R₀,hδ,hR₀,hm⟩ := mesh d hη hl
  refine ⟨δ,R₀,hδ,hR₀,?_⟩
  intro c F hf g v hg hd x hx w hw
  let R := (x.re-c)/2
  have hx' : c < x.re := by linarith
  have hf' (y : ℂ) (hy : dist y x ≤ R) : HAt F y := by
    apply hf
    rw [dist_eq_norm] at hy
    have h := (neg_le_abs (y-x).re).trans ((Complex.abs_re_le_norm _).trans hy)
    rw [Complex.sub_re] at h; unfold R at h; linarith
  have deck (m : ℕ) : hodgeNorm (F (x + m • Unipotent.turn)) (g (x + m • Unipotent.turn)) =
      hodgeNorm (F x) (g x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul,← add_assoc,hd _ (by simpa using hx'),ih]
  obtain ⟨N,hn,hw',hj⟩ := hm R hx
  let t := (N : ℂ) * Unipotent.turn
  obtain ⟨e,he⟩ := exists_hodge_coordinates (F x) rfl
  let P := fun u : ℂ ↦ e (g (x+t*u))
  have h0 : P 0 = e (g x) := by simp [P]
  have rep (u : ℂ) : P u = ∑ i ∈ Finset.range d, (x/Unipotent.turn + t/Unipotent.turn*u)^i • e (v i) := by
    unfold P; rw [hg, map_sum, show (x+t*u)/Unipotent.turn = x/Unipotent.turn + t/Unipotent.turn*u by ring]
    simp only [map_smul]
  have hb (j : ℕ) (h : j ≤ d) : ‖P j‖ ≤ 2 * ‖P 0‖ := by
    let y := x + t*j
    have hy : dist y x ≤ R*η := by rw [dist_eq_norm,show y-x = t*j by unfold y; abel]; exact hj j h
    have hk := (hs F x R hf' y hy (g y)).2
    have hy' : y = x + (N*j) • Unipotent.turn := by
      simp only [y,t,nsmul_eq_mul,Nat.cast_mul]; ring
    have hdeck : hodgeNorm (F y) (g y) = hodgeNorm (F x) (g x) := hy' ▸ deck (N*j)
    rw [h0,show P j = e (g y) from rfl, he,he,← hdeck]
    have hs1 := hodgeNorm_sq (F x) (g y)
    have hs2 := hodgeNorm_sq (F y) (g y)
    have hn' : 0 ≤ hodgeNorm (F y) (g y) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (hodgeNorm (F y) (g y))]
  have hu : ‖(w-x)/t‖ ≤ l := by
    rw [norm_div,← dist_eq_norm]; exact (div_le_iff₀ hn).mpr (hw.trans hw')
  have H := hp _ _ _ P rep hb _ hu
  have hw'' : x + t*((w-x)/t) = w := by
    rw [mul_div_cancel₀ _ (norm_pos_iff.mp hn : t ≠ 0)]; abel
  rw [h0, show P ((w-x)/t) = e (g w) by unfold P; rw [hw''], ← map_sub, he, he] at H
  exact H
end Window

section Projection
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}

/-- The filtration projection, not just an individual graded projection. -/
theorem contract (A : Flag M) (p : ℤ) (v : V) :
    hodgeNorm A (A.P p v) ≤ hodgeNorm A v := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i hi
  have h : A.Q i (A.P p v) = A.P p (A.Q i v) := by
    conv_lhs => rw [← A.sum_Q v, map_sum, map_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · rcases le_or_gt p i with he|he
      · rw [A.P_eq (A.pos.anti he (A.Q_mem i v).1),Q_on_grade A i (A.Q_mem i v),
          ite_eq_left rfl]
      · rw [P_above_grade A (A.Q_mem i v) he,map_zero]
    · intro j _ hj
      rcases le_or_gt p j with he|he
      · rw [A.P_eq (A.pos.anti he (A.Q_mem j v).1),Q_on_grade A i (A.Q_mem j v),
          ite_eq_right (Ne.symm hj)]
      · rw [P_above_grade A (A.Q_mem j v) he,map_zero]
  rcases le_or_gt p i with he|he
  · unfold Flag.mass
    rw [h,A.P_eq (A.pos.anti he (A.Q_mem i v).1),A.P_symm,
      A.P_eq (A.pos.anti he (A.Q_mem i v).1)]
  · refine le_trans (le_of_eq ?_) (A.mass_nonneg i v)
    unfold Flag.mass
    rw [h,P_above_grade A (A.Q_mem i v) he]; simp

private theorem push_horizontal {F : ℂ → Flag M} {x : ℂ} (e : V ≃ₗ[ℂ] V)
    (iso : ∀ v w, M.h (e v) (e w) = M.h v w) (hf : HAt F x) :
    HAt (FlagIsometry.push e iso ∘ F) x where
  rank i := by
    have eq (B : Flag M) : finrank ℂ ((FlagIsometry.push e iso B).fil i) =
        finrank ℂ (B.fil i) := (e.submoduleMap (B.fil i)).finrank_eq.symm
    simpa only [Function.comp_apply, eq] using hf.rank i
  lift i v hv := by
    obtain ⟨w,rfl⟩ := e.surjective v
    obtain ⟨s,hs,hsx,hd⟩ := hf.lift i w ((FlagIsometry.mem_push ..).mp hv)
    refine ⟨e ∘ s, ⟨(e.toContinuousLinearEquiv.analyticAt _).comp hs.hol,
      hs.mem.mono fun _ hy ↦ (FlagIsometry.mem_push ..).mpr hy⟩, congrArg e hsx, fun a ↦ ?_⟩
    have ha : fderiv ℂ (e ∘ s) x a = e (fderiv ℂ s x a) := DFunLike.congr_fun
      (e.toContinuousLinearEquiv.hasFDerivAt.comp x hs.hol.differentiableAt.hasFDerivAt).fderiv a
    rw [ha]
    exact (FlagIsometry.mem_push ..).mpr (hd _)

private theorem projection_tube (A : Flag M) (p : ℤ) :
    {B : Flag M | ∀ v, hodgeNorm A (B.P p v - A.P p v) ≤ hodgeNorm A v / 4} ∈ 𝓝 A := by
  obtain ⟨e,he⟩ := exists_hodge_coordinates A rfl
  let a := e.toContinuousLinearEquiv.toContinuousLinearMap
  let b := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := fun B : Flag M ↦ a.comp (((B.P p) - (A.P p)).comp b)
  have hc : Continuous L := by
    have hh := Flag.continuous_P (M := M) p
    unfold L; fun_prop
  have hl : ∀ᶠ B in 𝓝 A, ‖L B‖ < 1/4 := hc.norm.continuousAt.eventually
    (gt_mem_nhds (by norm_num [L] : ‖L A‖ < 1/4))
  filter_upwards [hl] with B hB v
  have h := ((L B).le_opNorm (e v)).trans (mul_le_mul_of_nonneg_right hB.le (norm_nonneg _))
  change ‖e (B.P p (e.symm (e v)) - A.P p (e.symm (e v)))‖ ≤ _ at h
  rw [LinearEquiv.symm_apply_apply,he,he] at h
  linarith

/-- Schwarz radius for motion of the filtration in the centre metric. -/
theorem projection_radius (M : Model V) (p : ℤ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : ℂ → Flag M) (x : ℂ) (R : ℝ),
      (∀ y, dist y x ≤ R → HAt F y) → ∀ y, dist y x ≤ R * δ → ∀ v,
        hodgeNorm (F x) ((F y).P p v - (F x).P p v) ≤ hodgeNorm (F x) v / 4 := by
  let shape (A : Flag M) : ↥M.steps → Fin (finrank ℂ V + 1) := fun i ↦
    ⟨finrank ℂ (A.grade i), Nat.lt_succ_of_le (A.grade i).finrank_le⟩
  have hc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k : Set.range shape,
      ∀ (F : ℂ → Flag M) (x : ℂ) (R : ℝ), shape (F x) = k.val →
      (∀ y, dist y x ≤ R → HAt F y) → ∀ y, dist y x ≤ R * δ → ∀ v,
        hodgeNorm (F x) ((F y).P p v - (F x).P p v) ≤ hodgeNorm (F x) v / 4 := by
    apply eventually_all.mpr
    rintro ⟨_,A,rfl⟩
    obtain ⟨d,hd,h⟩ := Flag.radius ℂ (projection_tube A p)
    refine (nhdsGT_basis 0).eventually_iff.mpr ⟨d,hd,?_⟩
    intro δ hδ F x R hx hf y hy v
    have hr : 0 ≤ R := nonneg_of_mul_nonneg_left ((dist_nonneg).trans hy) hδ.1
    obtain ⟨e,iso,he⟩ := exists_carries_isometry (A := F x) (B := A)
      (fun i hi ↦ congrArg Fin.val (congrFun hx ⟨i,hi⟩))
    let g := FlagIsometry.push e iso
    have hg (B : Flag M) : Carries e B (g B) := FlagIsometry.mem_push e iso B
    have heq : g (F x) = A := by
      apply MumfordTate.H.VHS.Flag.ext
      ext i w
      obtain ⟨u,rfl⟩ := e.surjective w
      rw [hg (F x) i u, he i u]
    have hh := h (g ∘ F) x R heq (fun z hz ↦ (push_horizontal e iso (hf z hz)).lineAt) y
      (hy.trans (mul_le_mul_of_nonneg_left hδ.2.le hr)) (e v)
    rw [Function.comp_apply,(hg (F y)).projection iso,he.projection iso,← map_sub,
      hodgeNorm, hodgeNorm, he.hodgeSq_eq iso, he.hodgeSq_eq iso] at hh
    exact hh
  obtain ⟨δ,hδ,h⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin) hc).exists
  exact ⟨δ,hδ,fun F x R ↦ h ⟨_,F x,rfl⟩ F x R rfl⟩

/-- A vector corrected at a nearby point has a uniformly invertible readout at
its centre, as soon as the correction satisfies the polynomial window estimate. -/
theorem coercive {A B : Flag M} {p : ℤ} {u w : V}
    (hp : ∀ v, hodgeNorm A (B.P p v - A.P p v) ≤ hodgeNorm A v / 4)
    (hd : hodgeNorm A (w-u) ≤ hodgeNorm A u / 8) (hw : w ∈ B.fil p) :
    hodgeNorm A u ≤ 3 * hodgeNorm A (A.P p u) := by
  have h₁ := hp w
  rw [B.P_eq hw] at h₁
  have h₂ := contract A p (w-u)
  rw [map_sub] at h₂
  obtain ⟨e,he⟩ := exists_hodge_coordinates A rfl
  simp only [← he,map_sub] at h₁ h₂ hd ⊢
  have h₃ := norm_sub_norm_le (e w) (e (A.P p w))
  have h₄ := norm_sub_norm_le (e (A.P p w)) (e (A.P p u))
  have h₅ := norm_sub_norm_le (e u) (e w)
  rw [norm_sub_rev (e u)] at h₅
  linarith [norm_nonneg (e u)]
end Projection

section Block
variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] {M : Model B} {T : Fin n → Module.End ℂ B}
    (hc : ∀ i j, Commute (T i) (T j)) (hu : ∀ χ : Character T, ∀ i, ‖χ.val i‖ = 1)
    (χ : Character T) (i : Fin n)
local instance (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    Algebra ℚ (Module.End ℂ W) := Algebra.compHom _ (algebraMap ℚ ℂ)

abbrev twist (z : ℂ) := correct (unip_nil hc χ i (char_ne hu χ i)) z

private theorem expansion (v : block T χ) :
    ∃ b : ℕ → B, ∀ z : ℂ, (twist hc hu χ i z v : B) =
      ∑ k ∈ Finset.range (nilpotencyClass (monodromyLog (unip hc χ i))),
        (z/Unipotent.turn)^k • b k := by
  let U := unip hc χ i
  let c : ℕ → block T χ := fun k ↦ ((k.factorial : ℚ)⁻¹ • monodromyLog U ^ k) v
  refine ⟨fun k ↦ (c k : B),fun z ↦ ?_⟩
  have h : twist hc hu χ i z v = ∑ k ∈ Finset.range (nilpotencyClass (monodromyLog U)),
      (z/Unipotent.turn)^k • c k := by
    change IsNilpotent.exp ((z / Unipotent.turn) • monodromyLog U) v = _
    have hn := pow_nilpotencyClass (monodromyLog_spec (unip_nil hc χ i (char_ne hu χ i))).1
    rw [IsNilpotent.exp_eq_sum (k := nilpotencyClass (monodromyLog U))
      (by rw [smul_pow, hn, smul_zero]), LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _; rw [smul_pow,smul_comm,LinearMap.smul_apply]
  rw [h,Submodule.coe_sum]; rfl

/-- Arbitrary complex character, including nonsemisimple blocks. The centre
and point of observation can move independently within the Schwarz window. -/
theorem block_window (M : Model B) (p : ℤ) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ (c : ℝ) (F : ℂ → Flag M),
      (∀ z : ℂ, c < z.re → HAt F z) →
      (∀ z : ℂ, c < z.re → ∀ v, hodgeNorm (F (z+Unipotent.turn)) (T i v) = hodgeNorm (F z) v) →
      ∀ x : ℂ, R₀ ≤ (x.re-c)/2 → ∀ w, dist w x ≤ (x.re-c)/2 * δ → ∀ v : block T χ,
        (twist hc hu χ i w v : B) ∈ (F w).fil p →
        hodgeNorm (F x) (twist hc hu χ i x v) ≤
          3 * hodgeNorm (F x) ((F x).P p (twist hc hu χ i x v)) := by
  obtain ⟨a,R₀,ha,hR,h⟩ := polynomial_window M (nilpotencyClass (monodromyLog (unip hc χ i)))
  obtain ⟨b,hb,hp⟩ := projection_radius M p
  refine ⟨min a b,R₀,lt_min ha hb,hR,?_⟩
  intro c F hf hd x hx w hw v hv
  have hr := hR.trans_le hx
  have hF (y : ℂ) (hy : dist y x ≤ (x.re-c)/2) : HAt F y := by
    apply hf; rw [dist_eq_norm] at hy
    have hh := (neg_le_abs (y-x).re).trans ((Complex.abs_re_le_norm _).trans hy)
    rw [Complex.sub_re] at hh; linarith
  refine coercive (hp F x _ hF w (hw.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le)))
    ?_ hv
  obtain ⟨d,hg⟩ := expansion hc hu χ i v
  refine h c F hf _ d hg ?_ x hx w (hw.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le))
  intro z hz
  rw [twist,correct_turn]
  change hodgeNorm (F (z+Unipotent.turn)) ((χ.val i)⁻¹ • T i (twist hc hu χ i z v : B)) = _
  rw [hodgeNorm_complex,norm_inv,hu χ i,inv_one,one_mul]
  exact hd z hz _

theorem logPart_block (t : Cn n) (v : block T χ) :
    logPart hc hu {i} t v.val = (twist hc hu χ i (-Complex.log (t i)) v : B) := by
  have e : (assemble hc).symm (logPart hc hu {i} t v.val) =
      (assemble hc).symm (twist hc hu χ i (-Complex.log (t i)) v : B) := by
    rw [split_single hc χ]
    funext ψ
    change component hc ψ (logPart hc hu {i} t v.val) = _
    rw [component_logPart]
    have hv : component hc ψ v.val = (Pi.single χ v : Pieces T) ψ := congrFun (split_single hc χ v) ψ
    rw [hv]
    by_cases h : ψ = χ
    · subst ψ; simp [Unipotent.gauge,orderedGauge,logBranch,twist]
    · simp [Pi.single_eq_of_ne h]
  exact (assemble hc).symm.injective e

theorem full_block (t : Cn n) (v : block T χ) :
    fullGauge hc hu {i} (logBranch {i} t) v.val = scalar {i} χ.val (logBranch {i} t) •
      (twist hc hu χ i (-Complex.log (t i)) v : B) := by
  rw [fullGauge_block hc hu χ,blockGauge_apply,Submodule.coe_smul_of_tower]
  simp [Unipotent.gauge,orderedGauge,logBranch,twist]
end Block

section Annulus
open Transverse BaseGauge
variable {n d : ℕ} {i : Fin n} {ρ : ℝ} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

private theorem widths {δ ε C : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (k : ℕ) (c R₀ : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∃ q : ℝ, 8 ≤ q ∧ 3 * (C * (1 + |s|)^k)^2 ≤ q * ε ∧
      R₀ ≤ (s-c)/2 ∧ Real.log q + 1 < s-c ∧
      Real.log q + 1 + 2*Real.pi ≤ (s-c)/2 * δ := by
  let a := min δ 1 / 8
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1/8 := by unfold a; gcongr; exact min_le_right _ _
  have ha₂ : a ≤ δ/8 := by unfold a; gcongr; exact min_le_left _ _
  have ht : Tendsto (fun s : ℝ ↦ 1+s) atTop atTop := tendsto_atTop.2 fun b ↦ by
    filter_upwards [eventually_ge_atTop b] with x hx; linarith
  have h₁ := (Real.tendsto_exp_div_pow_atTop (k*2)).comp (ht.const_mul_atTop ha)
  have h₂ := (ht.const_mul_atTop ha).eventually (eventually_ge_atTop (Real.log 8))
  have h₃ := (ht.const_mul_atTop ha).eventually (eventually_ge_atTop (1 + 2 * Real.pi))
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (2 * R₀ + c),
    eventually_ge_atTop (2*c+4),h₂,h₃,
    h₁.eventually (eventually_ge_atTop (3 * C^2 / (ε * a^(k*2))))] with s hs hr hc hq hp hb
  change 1 + 2 * Real.pi ≤ a * (1+s) at hp
  change 3 * C^2 / (ε * a^(k*2)) ≤ Real.exp (a*(1+s)) / (a*(1+s))^(k*2) at hb
  refine ⟨Real.exp (a*(1+s)),(Real.log_le_iff_le_exp (by norm_num)).mp hq,?_,by linarith,?_,?_⟩
  · rw [abs_of_nonneg hs, mul_pow,← pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow] at hb
    apply le_of_mul_le_mul_right _ (pow_pos ha (k*2))
    linarith only [hb]
  · rw [Real.log_exp]; nlinarith
  · rw [Real.log_exp]
    have hl : 2 * a * (1+s) ≤ (s-c)/2 * δ := by
      nlinarith [mul_le_mul_of_nonneg_right ha₂ (by linarith : 0 ≤ 1+s),
        mul_le_mul_of_nonneg_left hc hδ.le]
    linarith

private theorem angle {x z : ℂ} : dist (-Complex.log z) (-Complex.log x) ≤
    |Real.log ‖z‖ - Real.log ‖x‖| + 2*Real.pi := by
  rw [dist_neg_neg,dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.log_re,Complex.sub_im,Complex.log_im]
  linarith [abs_sub (Complex.arg z) (Complex.arg x),Complex.abs_arg_le_pi x,
    Complex.abs_arg_le_pi z]

private theorem annulus_log {r q : ℝ} (hr : 0 < r) (hq : 8 ≤ q) {z : ℂ}
    (hz : ‖z‖ ∈ Set.Icc (r/q) (q*r)) :
    ∀ᶠ w in 𝓝 z, 0 < ‖w‖ ∧ |Real.log ‖w‖ - Real.log r| < Real.log q + 1 := by
  have hq' : 0 < q := by linarith
  have hz' := (div_pos hr hq').trans_le hz.1
  have hl := Real.log_le_log (div_pos hr hq') hz.1
  have hu := Real.log_le_log hz' hz.2
  rw [Real.log_div hr.ne' hq'.ne'] at hl
  rw [Real.log_mul hq'.ne' hr.ne'] at hu
  have hc : ContinuousAt (fun w : ℂ ↦ |Real.log ‖w‖ - Real.log r|) z :=
    (((Real.continuousAt_log hz'.ne').comp continuousAt_id.norm).sub continuousAt_const).abs
  exact (continuousAt_id.norm.eventually (lt_mem_nhds hz')).and
    (hc.eventually (gt_mem_nhds (by dsimp; rw [abs_lt]; constructor <;> linarith)))

private theorem solve_circle {E : Cn n → Submodule ℂ W} {y : Cn n}
    (L : W →ₗ[ℂ] (Fin d → ℂ)) {K q : ℝ} (hr : 0 < ‖y i‖) (hq : 8 ≤ q)
    (h : ∀ z : ℂ, ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) → ∀ᶠ w in 𝓝 z,
      HasColumns E d (Function.update y i w) ∧ ∀ u ∈ E (Function.update y i w),
        ∀ v, L u = L v → ‖u‖ ≤ K * ‖v‖) (v : W) (hv : v ∈ E y) :
    ∃ f : ℂ → W, f (y i) = v ∧ ∀ z : ℂ, ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) →
      AnalyticAt ℂ f z ∧ f z ∈ E (Function.update y i z) ∧ ‖f z‖ ≤ K * ‖v‖ := by
  let t : ℂ → Cn n := Function.update y i
  let f (z : ℂ) := Classical.epsilon fun u ↦ u ∈ E (t z) ∧ L u = L v
  have ha (z : ℂ) : AnalyticAt ℂ t z := by
    apply analyticAt_pi_iff.mpr
    intro j; by_cases he : j = i
    · subst j; simp only [Function.update_self]; exact analyticAt_id
    · simp only [Function.update_of_ne he]; exact analyticAt_const
  have sol (z : ℂ) (hc : HasColumns E d (t z))
      (hb : ∀ u ∈ E (t z), ∀ v, L u = L v → ‖u‖ ≤ K * ‖v‖) :
      f z ∈ E (t z) ∧ L (f z) = L v ∧ ∀ u ∈ E (t z), L u = L v → u = f z := by
    have hi (u) (hu : u ∈ E (t z)) (hz : L u = 0) : u = 0 := by
      have := hb u hu 0 (hz.trans (map_zero L).symm)
      simpa using this
    obtain ⟨g,_,hg⟩ := hc.interpolate L hi (L v)
    have hh : f z ∈ E (t z) ∧ L (f z) = L v :=
      Classical.epsilon_spec (p := fun u ↦ u ∈ E (t z) ∧ L u = L v) ⟨_,hg.self_of_nhds⟩
    refine ⟨hh.1,hh.2,fun u hu he ↦ sub_eq_zero.mp (hi _ ((E _).sub_mem hu hh.1) ?_)⟩
    rw [map_sub,he,hh.2,sub_self]
  have hmid : ‖y i‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) := by
    refine ⟨(div_le_iff₀ (by linarith : 0 < q)).mpr ?_,?_⟩ <;> nlinarith
  obtain ⟨hc,hb⟩ := (h _ hmid).self_of_nhds
  refine ⟨f,((sol _ hc hb).2.2 v (by simpa [t] using hv) rfl).symm,?_⟩
  intro z hz
  obtain ⟨hc,hb⟩ := (h z hz).self_of_nhds
  obtain ⟨hf,he,_⟩ := sol z hc hb
  refine ⟨?_,hf,hb _ hf v he⟩
  obtain ⟨g,hg,hu⟩ := hc.interpolate L (fun u hu he ↦ by
    simpa using hb u hu 0 (he.trans (map_zero L).symm)) (L v)
  apply (hg.comp (ha z)).congr
  filter_upwards [(ha z).continuousAt.eventually hu,h z hz] with w hw hw'
  exact (sol w hw'.1 hw'.2).2.2 _ hw.1 hw.2

private theorem annular {E : Cn n → Submodule ℂ W} (hρ : 0 < ρ)
    (hc : ∀ y ∈ sncBox {i} ρ, HasColumns E d y) {δ R₀ C : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hw : ∀ᶠ y in 𝓝[sncBox {i} ρ] (0 : Cn n),
      R₀ ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 → ∃ L : W →ₗ[ℂ] (Fin d → ℂ),
      ∀ z : ℂ, Function.update y i z ∈ sncBox {i} ρ →
        dist (-Complex.log z) (-Complex.log (y i)) ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 * δ →
        ∀ u ∈ E (Function.update y i z), ∀ v, L u = L v →
          ‖u‖ ≤ 3 * (C * logs {i} y ^ k)^2 * ‖v‖) : AnnularLifts {i} E := by
  intro j hj ε hε
  obtain rfl := Finset.mem_singleton.mp hj
  rw [← snc_nhds_eq_regular _ hρ]
  have ht : Tendsto (fun y : Cn n ↦ ‖y j‖) (𝓝[sncBox {j} ρ] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((continuous_apply j : Continuous (fun y : Cn n ↦ y j)).norm.tendsto
        0).mono_left (nhdsWithin_le_nhds (s := sncBox {j} ρ))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact norm_pos_iff.mpr ((hy j).2 (Finset.mem_singleton_self _))
  have htop : Tendsto (fun y : Cn n ↦ -Real.log ‖y j‖) (𝓝[sncBox {j} ρ] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
  filter_upwards [hw,self_mem_nhdsWithin,
    htop.eventually (widths (C := C) hδ hε k (-Real.log ρ) R₀)] with y hy hb hq _ v hv
  obtain ⟨q,hq,hK,hR,hout,hd⟩ := hq
  obtain ⟨L,hL⟩ := hy hR
  have hr := norm_pos_iff.mpr ((hb j).2 (Finset.mem_singleton_self _))
  let K := 3 * (C * logs {j} y ^ k)^2
  have hK' : K ≤ q * ε := by simpa [K,logs] using hK
  have hx (z : ℂ) (hz : ‖z‖ ∈ Set.Icc (‖y j‖/q) (q*‖y j‖)) :
      ∀ᶠ w in 𝓝 z, HasColumns E d (Function.update y j w) ∧ ∀ u ∈ E (Function.update y j w),
        ∀ v, L u = L v → ‖u‖ ≤ K * ‖v‖ := by
    filter_upwards [annulus_log hr hq hz] with w ha
    have hm : Function.update y j w ∈ sncBox {j} ρ := by
      intro l; by_cases eq : l = j
      · subst l; rw [Function.update_self]
        refine ⟨(Real.log_lt_log_iff ha.1 hρ).mp ?_,fun _ ↦ norm_pos_iff.mp ha.1⟩
        linarith only [hout,(abs_lt.mp ha.2).2]
      · rw [Function.update_of_ne eq]; exact hb l
    exact ⟨hc _ hm,hL w hm (angle.trans (by linarith only [ha.2,hd]))⟩
  obtain ⟨f,hf,ha⟩ := solve_circle L hr hq hx v hv
  refine ⟨q,f,hq,hf,fun z hz ↦ ⟨(ha z hz).1,(ha z hz).2.1⟩,?_⟩
  intro z hz
  have he : ‖y j‖/q ≤ q*‖y j‖ := (div_le_iff₀ (by linarith : 0 < q)).mpr (by
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ q^2) hr.le])
  have hz' : ‖z‖ ∈ Set.Icc (‖y j‖/q) (q*‖y j‖) := hz.elim
    (fun h ↦ ⟨h.ge,h.le.trans he⟩) (fun h ↦ ⟨he.trans h.ge,h.le⟩)
  exact (ha z hz').2.2.trans (mul_le_mul_of_nonneg_right hK' (norm_nonneg v))
end Annulus

end Higgs.Plucker.RankDisk

open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
open Higgs.Plucker.Transverse Higgs.Plucker.RankDisk Higgs.Plucker.BaseGauge
namespace BoxMarking
variable {r h a} {n : ℕ} {i : Fin n} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
    (m : r.BoxMarking h a φ {i} ρ s)

/-- The actual normal slice, with all tangential coordinates free. The tested
vector lies in a single primary block, but the filtration need not split. -/
theorem disk_block_projection (p : ℤ) (χ : Character m.transition) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ y ∈ sncBox {i} ρ,
      R₀ ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 → ∀ z : ℂ,
      dist (-Complex.log z) (-Complex.log (y i)) ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 * δ →
      ∀ u ∈ m.gauged p (Function.update y i z), u ∈ block m.transition χ →
        let A := m.q (logBranch {i} y)
        let g := logPart m.commute m.character_unit {i} y
        hodgeNorm A (g u) ≤ 3 * hodgeNorm A (A.P p (g u)) := by
  obtain ⟨δ,R₀,hδ,hR,hw⟩ := block_window m.commute m.character_unit χ i
    (r.markedModel h a m.u) p
  refine ⟨δ,R₀,hδ,hR,?_⟩
  intro y hy hx z hz u hu hχ
  let t (w : ℂ) := Function.update (logBranch {i} y) i w
  have ht (w : ℂ) (h : -Real.log ρ < w.re) : t w ∈ logBox {i} ρ := by
    intro j; by_cases hj : j = i
    · subst j; simpa [t,logDomain] using h
    · unfold t; rw [Function.update_of_ne hj]; exact logBranch_mem hy j
  have ht' (w : ℂ) : AnalyticAt ℂ t w := by
    apply analyticAt_pi_iff.mpr
    intro j; by_cases hj : j = i
    · subst j; simp only [Function.update_self]; exact analyticAt_id
    · simp only [Function.update_of_ne hj]; exact analyticAt_const
  have he (w : ℂ) : t (w+Unipotent.turn) = step i (t w) := by
    funext j; by_cases hj : j = i
    · subst j; simp [t]
    · simp [t,Function.update_of_ne hj,step_other hj]
  have ht₀ : t (-Complex.log (y i)) = logBranch {i} y := by
    unfold t
    rw [show -Complex.log (y i) = logBranch {i} y i by simp [logBranch],Function.update_eq_self]
  have htz : t (-Complex.log z) = logBranch {i} (Function.update y i z) := by
    funext j; by_cases hj : j = i
    · subst j; simp [t,logBranch]
    · simp [t,logBranch,hj]
  let v : block m.transition χ := ⟨u,hχ⟩
  have hv : (RankDisk.twist m.commute m.character_unit χ i (-Complex.log z) v : Cn k) ∈
      (m.q (t (-Complex.log z))).fil p := by
    rw [htz]
    have hu' := (m.mem_gauged p v.val).mp hu
    rw [full_block m.commute m.character_unit χ i _ v, Function.update_self] at hu'
    exact (Submodule.smul_mem_iff _ (scalar_ne _ _ _)).mp hu'
  have hh := hw (-Real.log ρ) (m.q ∘ t) (fun w h ↦ (m.horiz _ (ht w h)).comp (ht' w))
    (fun w h v ↦ by
      rw [Function.comp_apply,he]
      exact m.transition_isometry (Finset.mem_singleton_self _) (ht w h) v)
    (-Complex.log (y i)) (by simpa only [Complex.neg_re,Complex.log_re] using hx)
    (-Complex.log z) (by simpa only [Complex.neg_re,Complex.log_re] using hz) v hv
  simp only [Function.comp_apply,ht₀] at hh
  dsimp only
  rw [logPart_block m.commute m.character_unit χ i y v]
  exact hh

/-- A genuine centre readout on one normal annulus. The cost is polylogarithmic
in the centre modulus, uniformly in the remaining (ordinary) coordinates. -/
theorem disk_block_readout (p : ℤ) (χ : Character m.transition) :
    ∃ (δ R₀ C : ℝ) (l : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ᶠ y in 𝓝[sncBox {i} ρ] (0 : Cn n),
      R₀ ≤ (-Real.log ‖y i‖ - -Real.log ρ)/2 → ∃ L : Cn k →ₗ[ℂ] (Fin (m.rankAtCenter p) → ℂ),
      ∀ z : ℂ, dist (-Complex.log z) (-Complex.log (y i)) ≤
        (-Real.log ‖y i‖ - -Real.log ρ)/2 * δ →
        ∀ u ∈ m.gauged p (Function.update y i z), u ∈ block m.transition χ →
        ∀ v, L u = L v → ‖u‖ ≤ 3 * (C * logs {i} y ^ l)^2 * ‖v‖ := by
  obtain ⟨δ,R₀,hδ,_,hproj⟩ := m.disk_block_projection p χ
  obtain ⟨C,l,hC,hbound⟩ := hodge_logs m.horiz m.hs m.hsρ
    (moderate_logPart m.commute m.character_unit {i} ρ)
  refine ⟨δ,R₀,C,l,hδ,hC,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with y hy hb hx
  let A := m.q (logBranch {i} y)
  let g := logPart m.commute m.character_unit {i} y
  let e := (finBasisOfFinrankEq ℂ (A.fil p) (m.rank_eq hb p)).equivFun
  let P := (A.P p).toLinearMap.codRestrict (A.fil p) (A.P_mem p)
  refine ⟨e.toLinearMap.comp (P.comp g.toLinearMap),?_⟩
  intro z hz u hu hχ v he
  have hp : A.P p (g u) = A.P p (g v) := congrArg Subtype.val
    (e.injective (show e (P (g u)) = e (P (g v)) from he))
  let K := C * logs {i} y ^ l
  have hk : 0 ≤ K := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) _)
  have ha : hodgeNorm A (g u) ≤ 3 * hodgeNorm A (A.P p (g u)) := hproj y hb hx z hz u hu hχ
  rw [hp] at ha
  calc
    ‖u‖ ≤ K * hodgeNorm A (g u) := (hy u).2
    _ ≤ K * (3 * (K * ‖v‖)) := mul_le_mul_of_nonneg_left (ha.trans
      (mul_le_mul_of_nonneg_left ((contract A p _).trans (hy v).1) (by norm_num))) hk
    _ = 3 * K^2 * ‖v‖ := by ring

/-- No asymptotic or rank assumption. Even when there are other eigenvalues,
only the step being tested has to land in this primary space. -/
theorem disk_limit_of_block (p : ℤ) (χ : Character m.transition)
    (hχ : ∀ t ∈ sncBox {i} ρ, m.gauged p t ≤ block m.transition χ) :
    finrank ℂ (limitSpan (𝓝[sncBox {i} ρ] (0 : Cn n)) (m.gauged p)) = m.rankAtCenter p := by
  have hρ := m.hs.trans m.hsρ
  obtain ⟨δ,R₀,C,l,hδ,_,hw⟩ := m.disk_block_readout p χ
  have ha : AnnularLifts {i} (m.gauged p) := by
    refine annular (C := C) (k := l) (R₀ := R₀) hρ (fun _ ht ↦ m.hasColumns_fullGauge p ht) hδ ?_
    filter_upwards [hw] with y hy hr
    obtain ⟨L,hL⟩ := hy hr
    exact ⟨L,fun z hz hd u hu ↦ hL z hd u hu (hχ _ hz hu)⟩
  rw [snc_nhds_eq_regular _ hρ]
  refine finrank_limitSpan_of_minimum ?_ ?_ ha.minimum
  · rw [← snc_nhds_eq_regular _ hρ]
    filter_upwards [self_mem_nhdsWithin] with t ht using m.hasColumns_fullGauge p ht
  · rw [← snc_nhds_eq_regular _ hρ]
    filter_upwards [self_mem_nhdsWithin] with t ht using (m.gauged_rank p ht).le

/-- One primary eigenvalue, with arbitrary Jordan sizes and no condition on the
phase. This includes all unipotent meridians. -/
theorem disk_limit_primary (p : ℤ) {μ : ℂ} (hn : IsNilpotent (m.transition i - μ • 1)) :
    finrank ℂ (limitSpan (𝓝[sncBox {i} ρ] (0 : Cn n)) (m.gauged p)) ≤ m.rankAtCenter p := by
  let c : Fin n → ℂ := fun j ↦ if j = i then μ else 1
  have ht : joint m.transition c = ⊤ := by
    apply top_unique
    intro u _
    simp only [joint,Submodule.mem_iInf]
    intro j; apply (Module.End.mem_maxGenEigenspace _ _ _).mpr
    by_cases he : j = i
    · subst j; obtain ⟨l,hl⟩ := hn
      exact ⟨l,by simp only [c,ite_true,hl,LinearMap.zero_apply]⟩
    · exact ⟨1,by simp [c,he,transition]⟩
  by_cases h₀ : joint m.transition c = ⊥
  · have hbot : (⊤ : Submodule ℂ (Cn k)) = ⊥ := ht.symm.trans h₀
    have h := Submodule.finrank_mono (show limitSpan (𝓝[sncBox {i} ρ] (0 : Cn n))
      (m.gauged p) ≤ ⊤ from le_top)
    rw [hbot,finrank_bot] at h
    exact h.trans (Nat.zero_le _)
  · exact (m.disk_limit_of_block p ⟨c,h₀⟩ (fun _ _ ↦ le_top.trans ht.ge)).le

variable {A : Finset (Fin n)}

theorem limit_primary_of_one_axis (m : r.BoxMarking h a φ A ρ s) (p : ℤ) (hA : A.card = 1)
    (hn : ∀ i ∈ A, ∃ μ : ℂ, IsNilpotent (m.transition i - μ • 1)) :
    finrank ℂ (limitSpan (𝓝[sncBox A ρ] (0 : Cn n)) (m.gauged p)) ≤ m.rankAtCenter p := by
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hA
  obtain ⟨_,hμ⟩ := hn i (Finset.mem_singleton_self _)
  exact m.disk_limit_primary p hμ
end BoxMarking

open LocalFrames
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

omit [IsOpenImmersion j.hom] in
/-- Single normal axis, not a restriction to a fixed transverse disc. -/
theorem rankBound_disk_primary (p : ℤ) (hd : I.n = 1)
    (hn : ∀ i ∈ normalAxes I.n I.C.dim, ∃ μ : ℂ, IsNilpotent (I.m.transition i - μ • 1)) :
    I.RankBound p := by
  refine I.m.limit_primary_of_one_axis p ?_ hn
  rw [normalAxes,Finset.card_image_of_injective _ (Fin.castAdd_injective _ _),
    Finset.card_univ,Fintype.card_fin,hd]

omit [IsOpenImmersion j.hom] in
theorem rankBound_disk_unipotent (p : ℤ) (hd : I.n = 1)
    (hn : ∀ i ∈ normalAxes I.n I.C.dim, IsNilpotent (I.m.transition i - 1)) :
    I.RankBound p :=
  I.rankBound_disk_primary p hd (fun i hi ↦ ⟨1,by simpa only [one_smul] using hn i hi⟩)

/-- Only the selected real meridian is tested, at the radius of the marking.
Triviality on omitted components follows from the actual transport. -/
theorem rankBound_disk_meridian (p : ℤ) (hd : I.n = 1)
    (hm : ∀ l, (I.ι l).val ∈ D.boundary.selected →
      IsNilpotent ((r.axisReturn D I.ι I.C I.m.hs I.m.hsρ l).val.toLinearMap - 1 :
        Module.End ℝ (Commutant (J := J) G H F.A F.q F.i₀))) : I.RankBound p := by
  obtain ⟨hu,_⟩ := r.crossing_unipotent h a D I.ι I.C I.m hm
  exact I.rankBound_disk_unipotent p hd (fun i _ ↦ hu i)

/-- No monodromy hypothesis is needed on an omitted normal component. -/
theorem rankBound_disk_omitted (p : ℤ) (hd : I.n = 1)
    (ho : ∀ l, (I.ι l).val ∉ D.boundary.selected) : I.RankBound p :=
  I.rankBound_disk_meridian p hd (fun l hl ↦ ((ho l) hl).elim)
end GeneralChart
end SelectedFrame.Restriction

#print axioms Higgs.Plucker.RankDisk.polynomial_window
#print axioms Higgs.Plucker.RankDisk.projection_radius
#print axioms SelectedFrame.Restriction.BoxMarking.disk_block_readout
#print axioms SelectedFrame.Restriction.BoxMarking.disk_limit_of_block
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_disk_primary
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_disk_unipotent
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_disk_meridian
#print axioms SelectedFrame.Restriction.GeneralChart.rankBound_disk_omitted
end Positive.Active
