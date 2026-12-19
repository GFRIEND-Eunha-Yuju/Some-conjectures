import HiggsPluckerFrame
import DengLogBounds
import DengMetricDual
import DengRemovable

/-! # §4.3. Hodge growth on the logarithmic cover of a punctured disc

A horizontal disc admits a uniform *relative* bound on the change of Hodge
metric. We normalize its centre by a polarization isometry, not by an element
of the discrete marking group. Iterating on a half-plane then costs only a
power of the logarithm. The marking on the cover need not descend.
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
  {M : Model V} {A B : Flag M}

private theorem core_equiv {E D : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (c : InnerProductSpace.Core ℂ E) (d : InnerProductSpace.Core ℂ D)
    (h : finrank ℂ E = finrank ℂ D) :
    ∃ e : E ≃ₗ[ℂ] D, ∀ v w, d.inner (e v) (e w) = c.inner v w := by
  let : InnerProductSpace.Core ℂ E := c
  let : InnerProductSpace.Core ℂ D := d
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : NormedAddCommGroup D := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore c.toCore
  let : InnerProductSpace ℂ D := InnerProductSpace.ofCore d.toCore
  let b := (stdOrthonormalBasis ℂ E).reindex (finCongr h)
  let e := b.repr.trans (stdOrthonormalBasis ℂ D).repr.symm
  exact ⟨e.toLinearEquiv, e.inner_map_map⟩

omit [FiniteDimensional ℂ V] in
@[instance_reducible] private def gradeCore (A : Flag M) (i : ℤ) : InnerProductSpace.Core ℂ (A.grade i) where
  inner x y := (sg i : ℂ) * M.h x y
  conj_inner_symm x y := by rw [map_mul, M.symm.eq]; simp
  re_inner_nonneg x := by
    change 0 ≤ ((sg i : ℂ) * M.h x x).re
    simpa using A.grade_nonneg x.property
  add_left x y z := by simp [mul_add]
  smul_left x y c := by simp [map_smulₛₗ, mul_left_comm]
  definite x hx := by
    by_contra hn
    have hp := A.grade_pos x.property (show (x : V) ≠ 0 from fun h ↦ hn (Subtype.ext h))
    have hz := congrArg Complex.re hx
    apply hp.ne'
    simpa using hz

private theorem grade_equiv (i : ℤ) (h : finrank ℂ (A.grade i) = finrank ℂ (B.grade i)) :
    ∃ e : A.grade i ≃ₗ[ℂ] B.grade i, ∀ x y, M.h (e x) (e y) = M.h x y := by
  obtain ⟨e,he⟩ := core_equiv (gradeCore A i) (gradeCore B i) h
  have hs : (sg i : ℂ) ≠ 0 := by simp [sg, zpow_ne_zero]
  exact ⟨e, fun x y ↦ mul_left_cancel₀ hs (he x y)⟩

private theorem grade_bot (A : Flag M) {i : ℤ} (hi : i ∉ M.steps) : A.grade i = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have e := Q_on_grade A i hv
  rw [A.Q_outside hi, ite_eq_left rfl] at e
  exact e.symm

/-- Transitivity within one graded dimension vector, without imposing a
lattice condition on the change of coordinates. -/
theorem exists_carries_isometry (h : ∀ i ∈ M.steps, finrank ℂ (A.grade i) = finrank ℂ (B.grade i)) :
    ∃ e : V ≃ₗ[ℂ] V, (∀ v w, M.h (e v) (e w) = M.h v w) ∧ Carries e A B := by
  have hr (i : ℤ) : finrank ℂ (A.grade i) = finrank ℂ (B.grade i) := by
    by_cases hi : i ∈ M.steps
    · exact h i hi
    · rw [grade_bot A hi, grade_bot B hi]
  choose e he using fun i ↦ grade_equiv i (hr i)
  let q (i : ℤ) := (A.Q i).toLinearMap.codRestrict (A.grade i) (A.Q_mem i)
  let T (i : ℤ) : V →ₗ[ℂ] V := (B.grade i).subtype.comp ((e i).toLinearMap.comp (q i))
  let f : V →ₗ[ℂ] V := ∑ i ∈ M.steps, T i
  have ht (i : ℤ) (v : V) : T i v ∈ B.grade i := (e i (q i v)).property
  have hf (i : ℤ) (hi : i ∈ M.steps) (v : V) : B.Q i (f v) = T i v := by
    simp only [f, LinearMap.sum_apply, map_sum, fun j ↦ Q_on_grade B i (ht j v)]
    simp [hi]
  have inj : Function.Injective f := by
    intro x y hxy
    rw [← A.sum_Q x, ← A.sum_Q y]
    apply Finset.sum_congr rfl
    intro i hi
    have eq : T i x = T i y := by rw [← hf i hi, ← hf i hi, hxy]
    exact congrArg Subtype.val ((e i).injective (show e i (q i x) = e i (q i y) from Subtype.ext eq))
  let d := LinearEquiv.ofBijective f ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨d, ?_, ?_⟩
  · intro x y
    change M.h (f x) (f y) = M.h x y
    conv_rhs => rw [← A.sum_Q y, map_sum]
    rw [show f y = ∑ i ∈ M.steps, T i y by simp [f],map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← B.h_Q' (f x) (ht i y), hf i hi, ← A.h_Q' x (A.Q_mem i y)]
    exact he i (q i x) (q i y)
  · intro p v
    change f v ∈ B.fil p ↔ v ∈ A.fil p
    have hp (x : V) : B.P p (f x) = f (A.P p x) := by
      conv_rhs => rw [← A.sum_Q x, map_sum, map_sum]
      rw [show f x = ∑ i ∈ M.steps, T i x by simp [f],map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases le_or_gt p i with hpi|hpi
      · rw [B.P_eq (B.pos.anti hpi (ht i x).1), A.P_eq (A.pos.anti hpi (A.Q_mem i x).1)]
        simp only [f,LinearMap.sum_apply]
        symm
        rw [Finset.sum_eq_single_of_mem i hi]
        · have hq : q i (A.Q i x) = q i x := Subtype.ext (by
            change A.Q i (A.Q i x) = A.Q i x
            rw [Q_on_grade A i (A.Q_mem i x),ite_eq_left rfl])
          exact congrArg (fun w ↦ (e i w : V)) hq
        · intro j _ hji
          have hq : q j (A.Q i x) = 0 := Subtype.ext (by
            change A.Q j (A.Q i x) = 0
            rw [Q_on_grade A j (A.Q_mem i x),ite_eq_right hji])
          simp [T,hq]
      · rw [P_above_grade B (ht i x) hpi, P_above_grade A (A.Q_mem i x) hpi,map_zero]
    rw [B.mem_iff,A.mem_iff,hp,inj.eq_iff]

/-- The squared Hodge norm, with no auxiliary energy weights: sum of the
positive signed polarizations of the orthogonal components. -/
def hodgeSq (A : Flag M) (v : V) : ℝ := ∑ i ∈ M.steps, A.mass i v

theorem hodgeSq_pos (A : Flag M) {v : V} (hv : v ≠ 0) : 0 < hodgeSq A v := by
  refine Finset.sum_pos' (fun i _ ↦ A.mass_nonneg i v) ?_
  by_contra! h
  apply hv
  exact (A.sum_Q v).symm.trans (Finset.sum_eq_zero fun i hi ↦
    by_contra fun hn ↦ (A.mass_pos hn).not_ge (h i hi))

@[simp] theorem hodgeSq_zero (A : Flag M) : hodgeSq A 0 = 0 := by
  simp [hodgeSq, Flag.mass]

theorem hodgeSq_nonneg (A : Flag M) (v : V) : 0 ≤ hodgeSq A v :=
  Finset.sum_nonneg fun i _ ↦ A.mass_nonneg i v

theorem hodgeSq_smul (A : Flag M) (v : V) (c : ℝ) :
    hodgeSq A (c • v) = c ^ 2 * hodgeSq A v := by
  simp [hodgeSq, Flag.mass, Finset.mul_sum, ← M.form_apply, pow_two]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem continuous_hodgeSq : Continuous (fun p : Flag M × V ↦ hodgeSq p.1 p.2) := by
  unfold hodgeSq Flag.mass
  fun_prop

theorem Carries.hodgeSq_eq {e : V ≃ₗ[ℂ] V} (he : Carries e A B)
    (iso : ∀ v w, M.h (e v) (e w) = M.h v w) (v : V) :
    hodgeSq B (e v) = hodgeSq A v := by
  simp only [hodgeSq, Flag.mass, he.graded_projection iso, iso]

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

private theorem hodgeSq_tube (A : Flag M) :
    {B : Flag M | ∀ v, hodgeSq B v ≤ 2 * hodgeSq A v ∧ hodgeSq A v ≤ 2 * hodgeSq B v} ∈ 𝓝 A := by
  let : ProperSpace V := FiniteDimensional.proper ℂ _
  have hc : Continuous (fun p : Flag M × V ↦ hodgeSq A p.2) :=
    (continuous_hodgeSq (M := M)).comp (f := fun p : Flag M × V ↦ (A,p.2))
      (continuous_const.prodMk continuous_snd)
  have hd := continuous_hodgeSq (M := M)
  obtain ⟨U,W,ho,_,ha,hw,hu⟩ := generalized_tube_lemma (isCompact_singleton (x := A))
    (isCompact_sphere (0 : V) 1) ((isOpen_lt hd ((continuous_const (y := (2 : ℝ))).mul hc)).inter
      (isOpen_lt hc ((continuous_const (y := (2 : ℝ))).mul hd))) (by
        rintro ⟨B,v⟩ ⟨hB,hv⟩
        change B = A at hB
        subst B
        have hp := hodgeSq_pos A (show v ≠ 0 by intro h; simp [h] at hv)
        exact ⟨show hodgeSq A v < 2 * hodgeSq A v by linarith,
          show hodgeSq A v < 2 * hodgeSq A v by linarith⟩)
  filter_upwards [ho.mem_nhds (ha (Set.mem_singleton A))] with B hB v
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have hh : hodgeSq B (‖v‖⁻¹ • v) < 2 * hodgeSq A (‖v‖⁻¹ • v) ∧
      hodgeSq A (‖v‖⁻¹ • v) < 2 * hodgeSq B (‖v‖⁻¹ • v) :=
    hu (a := (B, ‖v‖⁻¹ • v)) ⟨hB,hw (by simp [norm_smul,hp.ne'])⟩
  simp only [hodgeSq_smul] at hh
  field_simp at hh
  exact ⟨hh.1.le,by simpa only [mul_comm (2 : ℝ)] using hh.2.le⟩

/-- One scale works for every centre, every horizontal map and every vector.
The auxiliary norm on `V` is used only for compactness at a fixed centre. -/
theorem uniform_hodge_radius (M : Model V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : ℂ → Flag M) (x : ℂ) (R : ℝ),
      (∀ y, dist y x ≤ R → HAt F y) → ∀ y, dist y x ≤ R * δ → ∀ v,
        hodgeSq (F y) v ≤ 2 * hodgeSq (F x) v ∧ hodgeSq (F x) v ≤ 2 * hodgeSq (F y) v := by
  let shape (A : Flag M) : ↥M.steps → Fin (finrank ℂ V + 1) := fun i ↦
    ⟨finrank ℂ (A.grade i), Nat.lt_succ_of_le (A.grade i).finrank_le⟩
  have hc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k : Set.range shape,
      ∀ (F : ℂ → Flag M) (x : ℂ) (R : ℝ), shape (F x) = k.val →
      (∀ y, dist y x ≤ R → HAt F y) → ∀ y, dist y x ≤ R * δ → ∀ v,
        hodgeSq (F y) v ≤ 2 * hodgeSq (F x) v ∧ hodgeSq (F x) v ≤ 2 * hodgeSq (F y) v := by
    apply eventually_all.mpr
    rintro ⟨_,A,rfl⟩
    obtain ⟨d,hd,h⟩ := Flag.radius ℂ (hodgeSq_tube A)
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
    rw [Function.comp_apply, (hg (F y)).hodgeSq_eq iso, he.hodgeSq_eq iso] at hh
    exact hh
  obtain ⟨δ,hδ,h⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin) hc).exists
  exact ⟨δ,hδ,fun F x R ↦ h ⟨_,F x,rfl⟩ F x R rfl⟩

/-- Comparison at just one flag suffices to start the estimate. -/
private theorem hodgeSq_fixed (A : Flag M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : V, hodgeSq A v ≤ C * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ C * hodgeSq A v := by
  let : ProperSpace V := FiniteDimensional.proper ℂ _
  have hc : Continuous (fun v : V ↦ hodgeSq A v) :=
    (continuous_hodgeSq (M := M)).comp (f := fun v : V ↦ (A,v))
      (continuous_const.prodMk continuous_id)
  obtain ⟨c,hc',hl⟩ := (isCompact_sphere (0 : V) 1).exists_forall_le' hc.continuousOn
    (fun v hv ↦ hodgeSq_pos A (by intro h; simp [h] at hv))
  obtain ⟨d,hd⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max d c⁻¹, (inv_pos.mpr hc').trans_le (le_max_right _ _),fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by simp [norm_smul,hp.ne']
  have h1 := hl _ hu
  have h2 := hd _ hu
  rw [Real.norm_eq_abs,abs_of_nonneg (hodgeSq_nonneg _ _),hodgeSq_smul] at h2
  rw [hodgeSq_smul] at h1
  field_simp at h1 h2
  constructor
  · rw [mul_comm _ d] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hodgeSq_nonneg _ _))
    rw [le_inv_mul_iff₀ hc']
    exact h1

private theorem hodgeSq_chain {F : ℂ → Flag M} {c : ℝ} (hf : ∀ z : ℂ, c < z.re → HAt F z)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ (x : ℂ) (R : ℝ), (∀ y, dist y x ≤ R → HAt F y) → ∀ y, dist y x ≤ R * δ → ∀ v,
      hodgeSq (F y) v ≤ 2 * hodgeSq (F x) v ∧ hodgeSq (F x) v ≤ 2 * hodgeSq (F y) v)
    {r : ℝ} (hr : 1 ≤ r) (hc : 2 * c < r) {m : ℕ} (hm : 2 ≤ (1 + δ / 2) ^ m)
    (z : ℂ) (hz : r ≤ z.re) (hi : |z.im| ≤ r / 2 * δ) (v : V) :
    hodgeSq (F z) v ≤ 4 * z.re ^ m * hodgeSq (F r) v ∧
      hodgeSq (F r) v ≤ 4 * z.re ^ m * hodgeSq (F z) v := by
  let b := 1 + δ / 2
  have hb : 1 < b := by unfold b; linarith
  have hr' := one_pos.trans_le hr
  have step (x : ℝ) (hx : r ≤ x) (w : ℂ) (hw : dist w (x : ℂ) ≤ x / 2 * δ) :
      hodgeSq (F w) v ≤ 2 * hodgeSq (F x) v ∧ hodgeSq (F x) v ≤ 2 * hodgeSq (F w) v := by
    apply hd (x : ℂ) (x / 2) _ w hw v
    intro y hy
    apply hf
    rw [dist_comm, dist_eq_norm] at hy
    have h := (le_abs_self _).trans ((Complex.abs_re_le_norm ((x : ℂ) - y)).trans hy)
    rw [Complex.sub_re,Complex.ofReal_re] at h
    linarith
  have move (x t : ℝ) (hx : r ≤ x) (ht : x ≤ t) (ht' : t ≤ x * b) :=
    step x hx t (by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
      unfold b at ht'
      linarith)
  let a (n : ℕ) := r * b ^ n
  have ha (n) : r ≤ a n := le_mul_of_one_le_right hr'.le (one_le_pow₀ hb.le)
  have he (n) : a (n+1) = a n * b := by simp [a,pow_succ,mul_assoc]
  have it (n : ℕ) : hodgeSq (F (a n)) v ≤ 2 ^ n * hodgeSq (F r) v ∧
      hodgeSq (F r) v ≤ 2 ^ n * hodgeSq (F (a n)) v := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have h := move (a n) (a (n+1)) (ha n) (by
        rw [he]
        exact le_mul_of_one_le_right (hr'.le.trans (ha n)) hb.le) (he n).le
      constructor
      · refine h.1.trans ((mul_le_mul_of_nonneg_left ih.1 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
        rw [pow_succ']; ring
      · refine ih.2.trans ((mul_le_mul_of_nonneg_left h.2 (by positivity : (0 : ℝ) ≤ 2 ^ n)).trans_eq ?_)
        rw [pow_succ, mul_assoc]
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div hr').mpr hz) hb
  have ha' : a n ≤ z.re := by rw [show a n = _ from mul_comm r (b ^ n)]; exact (le_div_iff₀ hr').mp h₁
  have ha'' : z.re ≤ a n * b := by
    rw [← he,show a (n+1) = _ from mul_comm r (b ^ (n+1))]
    exact ((div_lt_iff₀ hr').mp h₂).le
  have hn : (2 : ℝ) ^ n ≤ z.re ^ m := by
    refine (pow_le_pow_left₀ (by norm_num) hm n).trans ?_
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith : 0 ≤ b) _)
      ((le_mul_of_one_le_left (pow_nonneg (by linarith : 0 ≤ b) _) hr).trans ha') _
  have hu := move (a n) z.re (ha n) ha' ha''
  have hv := step z.re hz z (by
    rw [dist_eq_norm,show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp,
      norm_mul, Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) hδ.le))
  have ht := it n
  constructor
  · have l := mul_le_mul_of_nonneg_right hn (hodgeSq_nonneg (F r) v)
    linarith only [ht.1, hu.1, hv.1, l]
  · have l := mul_le_mul_of_nonneg_right hn (hodgeSq_nonneg (F (a n)) v)
    have hz0 := hr'.le.trans hz
    have hu' := mul_le_mul_of_nonneg_left hu.2 (pow_nonneg hz0 m)
    have hv' := mul_le_mul_of_nonneg_left hv.2 (pow_nonneg hz0 m)
    linarith only [ht.2, l, hu', hv']

/-- A polynomial bound on every strip of bounded imaginary part. The exponent
is independent of the period map, the half-plane, and the strip width. -/
theorem hodgeSq_strip (M : Model V) :
    ∃ m : ℕ, ∀ {c : ℝ} {F : ℂ → Flag M}, (∀ z : ℂ, c < z.re → HAt F z) →
      ∀ W : ℝ, ∃ C r : ℝ, 1 ≤ C ∧ 1 ≤ r ∧ ∀ z : ℂ, r ≤ z.re → |z.im| ≤ W → ∀ v,
        hodgeSq (F z) v ≤ C * z.re ^ m * ‖v‖ ^ 2 ∧
          ‖v‖ ^ 2 ≤ C * z.re ^ m * hodgeSq (F z) v := by
  obtain ⟨δ,hδ,hd⟩ := uniform_hodge_radius M
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2:ℝ) (show 1 < 1 + δ / 2 by linarith)
  refine ⟨m,fun {c F} hf W ↦ ?_⟩
  let r := max (max 1 (2 * c + 1)) (2 * W / δ)
  have hr : 1 ≤ r := (le_max_left ..).trans (le_max_left ..)
  have hc : 2 * c < r := lt_of_lt_of_le (lt_add_one _) ((le_max_right ..).trans (le_max_left ..))
  have hw : W ≤ r / 2 * δ := by
    have h := (div_le_iff₀ hδ).mp (show 2 * W / δ ≤ r from le_max_right ..)
    linarith
  obtain ⟨K,hK,hk⟩ := hodgeSq_fixed (F r)
  refine ⟨max 1 (4 * K),r,le_max_left ..,hr,fun z hz hi v ↦ ?_⟩
  have h := hodgeSq_chain hf hδ (hd F) hr hc hm.le z hz (hi.trans hw) v
  have hp := pow_nonneg (zero_le_one.trans (hr.trans hz)) m
  have hl := mul_le_mul_of_nonneg_right (le_max_right 1 (4 * K)) hp
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    exact h.1.trans ((mul_le_mul_of_nonneg_left (hk v).1 (by positivity)).trans_eq (by ring))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (hodgeSq_nonneg _ _))
    exact (hk v).2.trans ((mul_le_mul_of_nonneg_left h.2 hK.le).trans_eq (by ring))

private theorem eventually_log_large (r : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < ‖t‖ ∧ r ≤ -Real.log ‖t‖ := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0 : ℂ) (Real.exp_pos (-r)))] with t ht hb
  have hp := norm_pos_iff.mpr (show t ≠ 0 from ht)
  exact ⟨hp, le_neg.mpr ((Real.log_lt_iff_lt_exp hp).mpr (by simpa using hb)).le⟩

/-- The actual squared metric and its inverse are logarithmically bounded,
uniformly for all vectors at once on the principal branch. -/
theorem hodgeSq_log_bound {c : ℝ} {F : ℂ → Flag M} (hf : ∀ z : ℂ, c < z.re → HAt F z) :
    ∃ (m : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ v,
      hodgeSq (F (-Complex.log t)) v ≤ C * |Real.log ‖t‖| ^ m * ‖v‖ ^ 2 ∧
        ‖v‖ ^ 2 ≤ C * |Real.log ‖t‖| ^ m * hodgeSq (F (-Complex.log t)) v := by
  obtain ⟨m,hm⟩ := hodgeSq_strip M
  obtain ⟨C,r,hC,hr,h⟩ := hm hf Real.pi
  refine ⟨m,C,hC,?_⟩
  filter_upwards [eventually_log_large r] with t ht v
  have he : (-Complex.log t).re = |Real.log ‖t‖| := by
    rw [Complex.neg_re,Complex.log_re,abs_of_nonpos (by linarith [ht.2] : Real.log ‖t‖ ≤ 0)]
  rw [← he]
  apply h
  · simpa only [Complex.neg_re,Complex.log_re] using ht.2
  · simpa only [Complex.neg_im,Complex.log_im,abs_neg] using Complex.abs_arg_le_pi t

/-- Hodge length of a vector in the marked fibre. -/
def hodgeNorm (A : Flag M) (v : V) : ℝ := Real.sqrt (hodgeSq A v)

@[simp] theorem hodgeNorm_sq (A : Flag M) (v : V) : hodgeNorm A v ^ 2 = hodgeSq A v :=
  Real.sq_sqrt (hodgeSq_nonneg A v)

private theorem core_coordinates {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (c : InnerProductSpace.Core ℂ E) {n : ℕ} (hn : finrank ℂ E = n) :
    ∃ e : E ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n), ∀ v, ‖e v‖ = Real.sqrt (c.inner v v).re := by
  let : InnerProductSpace.Core ℂ E := c
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore c.toCore
  let e := ((stdOrthonormalBasis ℂ E).reindex (finCongr hn)).repr
  refine ⟨e.toLinearEquiv,fun v ↦ ?_⟩
  exact (e.norm_map v).trans (InnerProductSpace.Core.norm_eq_sqrt_re_inner (𝕜 := ℂ) v)

/-- Realize the signed sum as a genuine Hilbert metric. No choice of a
holomorphic orthonormal basis is needed (or asserted). -/
theorem exists_hodge_coordinates (A : Flag M) {n : ℕ} (hn : finrank ℂ V = n) :
    ∃ e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n), ∀ v, ‖e v‖ = hodgeNorm A v := by
  let p (x y : V) := ∑ i ∈ M.steps, (sg i : ℂ) * M.h (A.Q i x) (A.Q i y)
  have hp (x : V) : (p x x).re = hodgeSq A x := by
    simp only [p,Complex.re_sum,hodgeSq,Flag.mass]
    apply Finset.sum_congr rfl
    intro i _
    rw [A.h_Q' x (A.Q_mem i x)]
    simp
  let c : InnerProductSpace.Core ℂ V := {
    inner := p
    conj_inner_symm := fun x y ↦ by simp [p,map_sum,M.symm.eq]
    re_inner_nonneg := fun x ↦ by
      change 0 ≤ (p x x).re
      rw [hp]; exact hodgeSq_nonneg _ _
    add_left := fun x y z ↦ by simp [p,mul_add,Finset.sum_add_distrib]
    smul_left := fun x y r ↦ by simp [p,map_smulₛₗ,Finset.mul_sum,mul_left_comm]
    definite := fun x hx ↦ by
      by_contra hn'
      have he := congrArg Complex.re (show p x x = 0 from hx)
      rw [hp,Complex.zero_re] at he
      exact (hodgeSq_pos A hn').ne he.symm }
  obtain ⟨e,he⟩ := core_coordinates c hn
  exact ⟨e,fun v ↦ (he v).trans (congrArg Real.sqrt (hp v))⟩

private theorem punctured_unit : ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < ‖t‖ ∧ ‖t‖ ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0 : ℂ) one_pos)] with t ht hb
  exact ⟨norm_pos_iff.mpr ht,(show ‖t‖ < 1 by simpa using hb).le⟩

private theorem length_bound {x y K : ℝ} (hK : 1 ≤ K) (hy : 0 ≤ y) (h : x ^ 2 ≤ K * y ^ 2) :
    x ≤ K * y := by
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans hK) hy)
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by decide : 2 ≠ (0:ℕ))) (sq_nonneg _))

/-- A single slow function controls both operator norms, not just the
length of each fixed vector with a vector-dependent exceptional set. -/
theorem exists_slow_hodge_bound {c : ℝ} {F : ℂ → Flag M} (hf : ∀ z : ℂ, c < z.re → HAt F z) :
    ∃ K : ℂ → ℝ, Deng.Slow (𝓝[≠] (0 : ℂ)) norm K ∧ (∀ t, 0 ≤ K t) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ v, hodgeNorm (F (-Complex.log t)) v ≤ K t * ‖v‖ ∧
        ‖v‖ ≤ K t * hodgeNorm (F (-Complex.log t)) v := by
  obtain ⟨m,C,hC,h⟩ := hodgeSq_log_bound hf
  have hc := zero_lt_one.trans_le hC
  have hl : Deng.Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ |Real.log ‖t‖| ^ m) := by
    simpa only [Real.rpow_natCast] using
      Deng.Slow.abs_log_rpow (m : ℝ) punctured_unit (Or.inl (Nat.cast_nonneg _))
  have hk := hl.bounded_mul (b := fun _ ↦ C) hc (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun _ ↦ by positivity)
  refine ⟨_,hk,fun _ ↦ by positivity,?_⟩
  filter_upwards [h,eventually_log_large 1] with t ht ht' v
  have h1 := one_le_pow₀ (n := m) (ht'.2.trans (neg_le_abs _))
  have h2 := one_le_mul_of_one_le_of_one_le hC h1
  constructor
  · apply length_bound h2 (norm_nonneg v)
    rw [hodgeNorm_sq]; exact (ht v).1
  · apply length_bound h2 (show 0 ≤ hodgeNorm _ v from Real.sqrt_nonneg _)
    rw [hodgeNorm_sq]; exact (ht v).2

/-- Zero weight in the Hodge metric is exactly zero weight in fixed marked
coordinates. The vector function need not be continuous across the branch cut. -/
theorem slow_hodgeNorm_iff {c : ℝ} {F : ℂ → Flag M} (hf : ∀ z : ℂ, c < z.re → HAt F z)
    (v : ℂ → V) :
    Deng.Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ hodgeNorm (F (-Complex.log t)) (v t)) ↔
      Deng.Slow (𝓝[≠] (0 : ℂ)) norm (norm ∘ v) := by
  obtain ⟨K,hK,hp,h⟩ := exists_slow_hodge_bound hf
  have hr := punctured_unit.mono fun _ ht ↦ ht.1
  constructor
  · intro hs
    exact (hK.mul hs hr (Eventually.of_forall hp) (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)).mono
      (h.mono fun t ht ↦ (ht (v t)).2)
  · intro hs
    exact (hK.mul hs hr (Eventually.of_forall hp) (Eventually.of_forall fun _ ↦ norm_nonneg _)).mono
      (h.mono fun t ht ↦ (ht (v t)).1)

/-- For *single-valued* holomorphic coordinate functions, zero Hodge weight
characterizes removability. No such single-valuedness is asserted for an
arbitrary flat section of the original system. -/
theorem slow_hodgeNorm_iff_removable {c : ℝ} {F : ℂ → Flag M}
    (hf : ∀ z : ℂ, c < z.re → HAt F z) {v : ℂ → V} {R : ℝ} (hR : 0 < R)
    (hv : DifferentiableOn ℂ v (ball 0 R \ {0})) :
    Deng.Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ hodgeNorm (F (-Complex.log t)) (v t)) ↔
      ∃ w : V, AnalyticOnNhd ℂ (Function.update v 0 w) (ball 0 R) := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  rw [slow_hodgeNorm_iff hf]
  refine ⟨fun hs ↦ ⟨_,hs.removable hR hv⟩,?_⟩
  rintro ⟨w,hw⟩ ε hε
  have hc := (hw _ (mem_ball_self hR)).continuousAt.tendsto.norm
  rw [Function.update_self] at hc
  refine ⟨‖w‖ + 1,by positivity,?_⟩
  filter_upwards [punctured_unit,mem_nhdsWithin_of_mem_nhds
    (hc.eventually (gt_mem_nhds (lt_add_one _)))] with t ht hb
  rw [Function.update_of_ne (norm_pos_iff.mp ht.1)] at hb
  have hh := Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (neg_nonpos.mpr hε.le)
  rw [Real.one_rpow] at hh
  exact hb.le.trans (le_mul_of_one_le_right (by positivity) hh)

/-- In finite marked coordinates the measured columns and a biorthogonal
dual have zero weight. The synthesis lower bound required by Deng's metric
dual lemma is a consequence of horizontality here. The Hilbert realization
is pointwise; it need not vary holomorphically with `t`. -/
theorem exists_disc_metric_dual {n : ℕ} {N : Model (Fin n → ℂ)} {F : ℂ → Flag N} {c : ℝ}
    (hf : ∀ z : ℂ, c < z.re → HAt F z) :
    ∃ (e : ℂ → (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n))
      (d : Fin n → ℂ → EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ),
      (∀ t v, ‖e t v‖ = hodgeNorm (F (-Complex.log t)) v) ∧
      (∀ i, Deng.Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ ‖e t (Pi.single i 1)‖)) ∧
      (∀ i, Deng.Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ ‖d i t‖)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i j, d i t (e t (Pi.single j 1)) = if i = j then 1 else 0 := by
  choose e he using fun t : ℂ ↦ exists_hodge_coordinates (F (-Complex.log t)) (finrank_fin_fun ℂ)
  obtain ⟨K,hK,_,h⟩ := exists_slow_hodge_bound hf
  have lower : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : Fin n → ℂ,
      ‖u‖ ≤ K t * ‖∑ i, u i • e t (Pi.single i 1)‖ := by
    filter_upwards [h] with t ht u
    have hu : ∑ i, u i • (Pi.single i 1 : Fin n → ℂ) = u := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← show e t u = ∑ i, u i • e t (Pi.single i 1) by
      simpa only [map_sum,map_smul] using congrArg (e t) hu.symm, he]
    exact (ht u).2
  obtain ⟨d,hd,hd'⟩ := Deng.exists_eventually_metric_dual
    (V := fun _ : ℂ ↦ EuclideanSpace ℂ (Fin n)) (v := fun t i ↦ e t (Pi.single i 1)) lower
  refine ⟨e,d,he,fun i ↦ hK.mono ?_,fun i ↦ hK.mono (hd.mono fun _ ht ↦ ht i),hd'⟩
  filter_upwards [h] with t ht
  rw [he]
  simpa only [Pi.norm_single,norm_one,mul_one] using (ht (Pi.single i 1)).1

end Higgs.Plucker

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection LogPullback

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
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
    {ρ s : ℝ} {φ : ℂ → P.O.ratPt}

/-- Lift the *given* punctured disc to a based marking over its logarithmic
cover. Flatness identifies the polarization over the entire half-plane;
no fixed point for a meridian, sheet, or prior period lift is required. -/
theorem exists_log_marking (hp : HolOn φ (punctured ρ)) (hs : 0 < s) (hsρ : s < ρ)
    (u : r.v ⁻¹' {φ s}) :
    ∃ (σ : ℂ → r.V) (q : ℂ → Flag (r.markedModel h a u.val)),
      ContinuousOn σ {z : ℂ | -Real.log ρ < z.re} ∧ σ (-Real.log s : ℝ) = u.val ∧
        ∀ z : ℂ, -Real.log ρ < z.re → r.v (σ z) = φ (Complex.exp (-z)) ∧
          (q z).fil = r.markedFil h a (σ z) ∧ HAt q z := by
  classical
  let U := {z : ℂ | -Real.log ρ < z.re}
  let z₀ : ℂ := (-Real.log s : ℝ)
  let p : ℂ → ℂ := fun z ↦ Complex.exp (-z)
  have hz₀ : z₀ ∈ U := neg_lt_neg (Real.log_lt_log hs hsρ)
  have ep : p z₀ = s := by simp [p,z₀,← Complex.ofReal_exp,Real.exp_log hs]
  have hm (z : ℂ) (hz : z ∈ U) : p z ∈ punctured ρ := by
    refine ⟨Complex.exp_ne_zero _,?_⟩
    rw [show p z = Complex.exp (-z) from rfl,Complex.norm_exp,Complex.neg_re]
    exact (Real.lt_log_iff_exp_lt (hs.trans hsρ)).mp (neg_lt.mp hz)
  have hp' (z : ℂ) (hz : z ∈ U) : HolAt (φ ∘ p) z :=
    (hp (hm z hz)).comp (holAt_of_analyticAt analyticAt_id.neg.cexp)
  have hc : ContinuousOn (φ ∘ p) U := fun z hz ↦ (hp' z hz).continuousAt.continuousWithinAt
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let : ContractibleSpace U := (convex_halfSpace_re_gt _).contractibleSpace ⟨z₀,hz₀⟩
  let : LocallyPathConnectedSpace U := (convex_halfSpace_re_gt _).locallyPathConnectedSpace
  let d : C(↥U,P.O.ratPt) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨l,⟨hl₀,hl⟩,_⟩ := r.hv.existsUnique_continuousMap_lifts d ⟨z₀,hz₀⟩ u.val (by
    change r.v u.val = φ (p z₀)
    rw [ep]; exact u.property)
  let σ : ℂ → r.V := Function.extend Subtype.val l (fun _ ↦ u.val)
  have eq (z : U) : σ z.val = l z := Subtype.val_injective.extend_apply _ _ _
  have hcσ : ContinuousOn σ U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show U.domRestrict σ = ⇑l from funext eq]
    exact l.continuous
  have hb : σ z₀ = u.val := (eq ⟨z₀,hz₀⟩).trans hl₀
  have he (z : ℂ) (hz : z ∈ U) : r.v (σ z) = φ (p z) :=
    (congrArg r.v (eq ⟨z,hz⟩)).trans (congrFun hl ⟨z,hz⟩)
  have hy (z : ℂ) (hz : z ∈ U) : r.markedPairing b u.val = r.markedPairing b (σ z) := by
    rw [← hb]
    exact ((r.markedPairing_flat h).comp_continuous
      (continuousOn_iff_continuous_domRestrict.mp hcσ)).apply_eq_of_preconnectedSpace ⟨z₀,hz₀⟩ ⟨z,hz⟩
  let q : ℂ → Flag (r.markedModel h a u.val) := fun z ↦
    if hz : z ∈ U then ⟨_,r.marked_positive h a (hy z hz)⟩
    else ⟨_,r.marked_positive h a rfl⟩
  have hq (z : ℂ) (hz : z ∈ U) : (q z).fil = r.markedFil h a (σ z) := by
    simp only [q,dite_eq_left hz]
  refine ⟨σ,q,hcσ,hb,fun z hz ↦ ⟨he z hz,hq z hz,?_⟩⟩
  have hd : HolAt (r.v ∘ σ) z := (hp' z hz).congr
    ((ho.eventually_mem hz).mono fun w hw ↦ (he w hw).symm)
  exact (r.marked_horizontal h a (ho.continuousOn_iff.mp hcσ hz) hd).congr
    ((ho.eventually_mem hz).mono fun w hw ↦ (hq w hw).symm)

/-- A holomorphic punctured disc in the selected patch supplies its own
logarithmic marking, Hodge metric and two-sided growth estimate. Neither
an initial point of the covering nor a trivial meridian is an input. The
analytic extension criterion concerns single-valued coordinate functions. -/
theorem exists_disc_hodge_growth (hp : HolOn φ (punctured ρ)) (hρ : 0 < ρ) :
    let s := ρ / 2
    let n := finrank ℂ (chartSpace G b F.A F.q F.i₀)
    let a₀ := (finBasis ℂ (chartSpace G b F.A F.q F.i₀)).equivFun.symm.trans
      (identify F.i₀ F.C b r.b)
    ∃ (u : r.v ⁻¹' {φ s}) (σ : ℂ → r.V) (q : ℂ → Flag (r.markedModel h a₀ u.val)),
      ContinuousOn σ {z : ℂ | -Real.log ρ < z.re} ∧ σ (-Real.log s : ℝ) = u.val ∧
      (∀ z : ℂ, -Real.log ρ < z.re → r.v (σ z) = φ (Complex.exp (-z)) ∧
        (q z).fil = r.markedFil h a₀ (σ z) ∧ HAt q z) ∧
      (∀ t ∈ punctured ρ, r.v (σ (-Complex.log t)) = φ t ∧
        (q (-Complex.log t)).fil = r.markedFil h a₀ (σ (-Complex.log t))) ∧
      (∃ (m : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ v,
        hodgeSq (q (-Complex.log t)) v ≤ C * |Real.log ‖t‖| ^ m * ‖v‖ ^ 2 ∧
        ‖v‖ ^ 2 ≤ C * |Real.log ‖t‖| ^ m * hodgeSq (q (-Complex.log t)) v) ∧
      ∀ v : ℂ → Fin n → ℂ, DifferentiableOn ℂ v (ball 0 ρ \ {0}) →
        (Deng.Slow (𝓝[≠] (0 : ℂ)) norm (fun t ↦ hodgeNorm (q (-Complex.log t)) (v t)) ↔
          ∃ w, AnalyticOnNhd ℂ (Function.update v 0 w) (ball 0 ρ)) := by
  intro s n a₀
  obtain ⟨x,hx⟩ := F.B.onto (φ s)
  obtain ⟨y,hy⟩ := F.C.surj (F.B.obj x)
  let w := (r.comparison.fiber x).symm ⟨y,hy⟩
  let u : r.v ⁻¹' {φ s} := ⟨w.val,(show r.v w.val = F.B.base x from w.property).trans hx⟩
  obtain ⟨σ,q,hσ,hb,hq⟩ := r.exists_log_marking h a₀ hp (half_pos hρ) (half_lt_self hρ) u
  have hf : ∀ z : ℂ, -Real.log ρ < z.re → HAt q z := fun z hz ↦ (hq z hz).2.2
  refine ⟨u,σ,q,hσ,hb,hq,?_,hodgeSq_log_bound hf,fun _ hv ↦ slow_hodgeNorm_iff_removable hf hρ hv⟩
  intro t ht
  have hz : -Real.log ρ < (-Complex.log t).re := by
    rw [Complex.neg_re,Complex.log_re]
    exact neg_lt_neg (Real.log_lt_log (norm_pos_iff.mpr ht.1) ht.2)
  refine ⟨?_,(hq _ hz).2.1⟩
  simpa only [neg_neg,Complex.exp_log ht.1] using (hq _ hz).1

end SelectedFrame.Restriction
end Positive.Active
end

#print axioms Positive.Active.Higgs.Plucker.exists_carries_isometry
#print axioms Positive.Active.Higgs.Plucker.uniform_hodge_radius
#print axioms Positive.Active.Higgs.Plucker.hodgeSq_strip
#print axioms Positive.Active.Higgs.Plucker.hodgeSq_log_bound
#print axioms Positive.Active.Higgs.Plucker.exists_hodge_coordinates
#print axioms Positive.Active.Higgs.Plucker.exists_slow_hodge_bound
#print axioms Positive.Active.Higgs.Plucker.slow_hodgeNorm_iff
#print axioms Positive.Active.Higgs.Plucker.slow_hodgeNorm_iff_removable
#print axioms Positive.Active.Higgs.Plucker.exists_disc_metric_dual
#print axioms Positive.Active.SelectedFrame.Restriction.exists_log_marking
#print axioms Positive.Active.SelectedFrame.Restriction.exists_disc_hodge_growth
