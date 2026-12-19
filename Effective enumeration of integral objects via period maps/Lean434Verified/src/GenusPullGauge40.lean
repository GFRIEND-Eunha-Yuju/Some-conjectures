import DengOneDegree
import DengActiveMono
import DengSNCAtlas

/-! Real log gauges on the full inverse divisor.  Ramified pullback is
not a pullback of reduced equations: the pullback of each analytic factor
has to be written in a new local coordinate system with its multiplicities. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
namespace PullGauge
variable {n : ℕ} {x : Cn n} {f g : Cn n → ℂ}

private theorem divide_axis {i : Fin n} (hf : HolAt f x)
    (hz : ∀ᶠ y in 𝓝 x, y i = 0 → f y = 0) :
    ∃ u : Cn n → ℂ, HolAt u x ∧ ∀ᶠ y in 𝓝 x, f y = y i * u y := by
  have hp := regular_coordinate x i
  obtain ⟨u, hu, he⟩ := hp.divide hf.analyticAt hz
  refine ⟨u,holAt_iff.mpr hu,analytic_eq_of_off hp.1 hp.nonzero hf.analyticAt (hp.1.mul hu) ?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with y hy hn
  exact (show f y = y i * u y by rw [hy,mul_div_cancel₀ _ (show y i ≠ 0 from hn)])

private theorem split_axis {i : Fin n} (hf : HolAt f x) (hg : HolAt g x)
    (hz : ∀ᶠ y in 𝓝 x, y i = 0 → f y * g y = 0) :
    (∃ u : Cn n → ℂ, HolAt u x ∧ ∀ᶠ y in 𝓝 x, f y = y i * u y) ∨
    (∃ u : Cn n → ℂ, HolAt u x ∧ ∀ᶠ y in 𝓝 x, g y = y i * u y) := by
  classical
  by_cases hi : x i = 0
  · let p (y : Cn n) : Cn n := Function.update y i 0
    have he : p x = x := by simp [p,← hi]
    have hp : HolAt p x := by
      apply regAt_pi.mpr
      intro j
      by_cases hj : j = i
      · subst j; simpa [p] using (show HolAt (fun _ : Cn n => (0 : ℂ)) x from regAt_const)
      · simpa [p,hj] using (show HolAt (fun y : Cn n => y j) x from regAt_apply j)
    have h₁ : HolAt (f ∘ p) x := (show HolAt f (p x) by rwa [he]).comp hp
    have h₂ : HolAt (g ∘ p) x := (show HolAt g (p x) by rwa [he]).comp hp
    have heq : holGerm x (f ∘ p) * holGerm x (g ∘ p) = 0 := by
      rw [← holGerm_mul h₁ h₂,holGerm_eq_zero_iff (h₁.mul h₂)]
      have ht : Tendsto p (𝓝 x) (𝓝 x) := by simpa only [he] using hp.continuousAt.tendsto
      filter_upwards [ht.eventually hz] with y hy using hy (by simp [p])
    rcases mul_eq_zero.mp heq with h|h
    · left; apply divide_axis hf
      filter_upwards [(holGerm_eq_zero_iff h₁).mp h] with y hy e
      simpa [Function.comp_apply,p,← e] using hy
    · right; apply divide_axis hg
      filter_upwards [(holGerm_eq_zero_iff h₂).mp h] with y hy e
      simpa [Function.comp_apply,p,← e] using hy
  · left; apply divide_axis hf
    filter_upwards [(continuous_apply i).continuousAt.eventually_ne hi] with y hy e using (hy e).elim

private theorem hol_list (x : Cn n) (l : List (Fin n)) :
    HolAt (fun y : Cn n => (l.map y).prod) x := by
  induction l with
  | nil => simpa using (show HolAt (fun _ : Cn n => (1 : ℂ)) x from regAt_const)
  | cons i l ih => simpa only [List.map_cons,List.prod_cons] using (regAt_apply i).mul ih

private theorem extract (l : List (Fin n)) (hf : HolAt f x) (hg : HolAt g x)
    (he : ∀ᶠ y in 𝓝 x, f y * g y = (l.map y).prod) :
    ∃ (u : Cn n → ℂ) (e : Fin n → ℕ), HolAt u x ∧ u x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, f y = u y * ∏ j, y j ^ e j := by
  induction l generalizing f g with
  | nil =>
    have h : f x * g x = 1 := by simpa using he.self_of_nhds
    exact ⟨f,0,hf,left_ne_zero_of_mul (h.trans_ne one_ne_zero),by simp⟩
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons] at he
    have hz : ∀ᶠ y in 𝓝 x, y i = 0 → f y * g y = 0 := by
      filter_upwards [he] with y hy hi; rw [hy,hi,zero_mul]
    have hp := regular_coordinate x i
    rcases split_axis hf hg hz with ⟨v,hv,ev⟩|⟨v,hv,ev⟩
    · have h : ∀ᶠ y in 𝓝 x, v y * g y = (l.map y).prod := by
        apply analytic_eq_of_off hp.1 hp.nonzero (hv.mul hg).analyticAt (hol_list x l).analyticAt
        apply eventually_nhdsWithin_iff.mpr
        filter_upwards [he,ev] with y hy ey hn
        exact mul_left_cancel₀ (show y i ≠ 0 from hn) (by rw [← mul_assoc,← ey,hy])
      obtain ⟨u,e,hu,hn,eu⟩ := ih hv hg h
      refine ⟨u,fun j => (if j = i then 1 else 0) + e j,hu,hn,?_⟩
      filter_upwards [ev,eu] with y hy ey
      rw [hy,ey]; simp only [pow_add,Finset.prod_mul_distrib]
      have hj : (∏ j, y j ^ (if j = i then 1 else 0 : ℕ)) = y i := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [hj,mul_left_comm]
    · apply ih hf hv
      apply analytic_eq_of_off hp.1 hp.nonzero (hf.mul hv).analyticAt (hol_list x l).analyticAt
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [he,ev] with y hy ey hn
      exact mul_left_cancel₀ (show y i ≠ 0 from hn) (by rw [mul_left_comm,← ey,hy])

private theorem factor_coord {X : Type} [TopologicalSpace X] [Plots X] {z : X} {a : X → Cn n}
    (ha : HolIsoAt a z) {f g : X → ℂ} (hf : HolAt f z) (hg : HolAt g z) (N : ℕ)
    (he : ∀ᶠ y in 𝓝 z, f y * g y = (∏ j, a y j) ^ N) :
    ∃ (u : X → ℂ) (e : Fin n → ℕ), HolAt u z ∧ u z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, f y = u y * ∏ j, a y j ^ e j := by
  obtain ⟨b,hb,rfl,_⟩ := ha.exists_chart_subset (Filter.univ_mem : Set.univ ∈ 𝓝 z)
  let l := (List.replicate N (List.ofFn (id : Fin n → Fin n))).flatten
  have ht : HolAt b.symm (b z) := (b.symm.holIsoAt (b.map_source hb)).holAt
  have hl := b.left_inv hb
  have eh : ∀ᶠ y in 𝓝 (b z), (f ∘ b.symm) y * (g ∘ b.symm) y = (l.map y).prod := by
    have hd : Tendsto b.symm (𝓝 (b z)) (𝓝 z) := by simpa only [hl] using ht.continuousAt.tendsto
    filter_upwards [hd.eventually he,b.open_target.eventually_mem (b.map_source hb)] with y hy hy'
    simp [Function.comp_apply,hy,b.right_inv hy',l,List.map_flatten,List.prod_flatten,List.map_ofFn,List.prod_ofFn]
  obtain ⟨u,e,hu,hn,eu⟩ := extract l ((show HolAt f (b.symm (b z)) by rwa [hl]).comp ht)
    ((show HolAt g (b.symm (b z)) by rwa [hl]).comp ht) eh
  refine ⟨u ∘ b,e,hu.comp ha.holAt,hn,?_⟩
  filter_upwards [ha.holAt.continuousAt.eventually eu,b.open_source.eventually_mem hb] with y h hy
  simpa only [Function.comp_apply,b.left_inv hy] using h

variable {Y Z : SchFT ℂ} {E : Set Y.X} {μ : Z ⟶ Y} {z : Z.ratPt} {d : ℕ}

/-- A power of the *reduced* equation upstairs is divisible, as a germ,
by the unreduced pullback of the downstairs equation. -/
private theorem divisible (hc : IsClosed E) (a : Equation E (μ.pt z))
    (b : Equation (μ.hom ⁻¹' E) z) :
    ∃ (N : ℕ) (u : Z.ratPt → ℂ), HolAt u z ∧
      ∀ᶠ p in 𝓝 z, a.evalFn (μ.pt p) * u p = b.evalFn p ^ N := by
  obtain ⟨N,_,h⟩ := reduced_power μ hc
  rw [le_iff_stalk] at h
  have hi := h z.val.support
  have ha : (boundaryIdeal E).stalk (μ.hom z.val.support) =
      Ideal.span {a.a (μ.hom z.val.support)} := a.gen
  rw [stalk_pow,b.gen,Ideal.span_singleton_pow,stalk_comap,ha,Ideal.map_span,
      Set.image_singleton,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton] at hi
  obtain ⟨u,hu⟩ := hi
  obtain ⟨c,hr,he⟩ := Z.X.exists_regAt u
  have hb : Z.X.RegAt z.val.support (b.a ^ N) :=
    (Z.X.regAtSubring z.val.support).pow_mem b.regular N
  have hs := hb.eventuallyEq ((a.regular.map μ.hom z.val.support).mul hr)
    (by rw [Pi.pow_apply,Pi.mul_apply,he]; exact hu)
  have ht : Tendsto (fun p : Z.ratPt => p.val.support) (𝓝 z) (𝓝 z.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto z
  refine ⟨N,fun p => p.val.eval c,hr.holAt_eval.comp regAt_subtype_val,?_⟩
  filter_upwards [ht.eventually hs] with p hp
  change (μ.hom.pt p.val).eval a.a * p.val.eval c = (p.val.eval b.a) ^ N
  rw [Scheme.pt.eval_pt,← map_pow,← map_mul]
  exact congrArg p.val.evalOs hp.symm

/-- Simultaneous monomialisation for *arbitrary* holomorphic factors in a
log gauge, without assuming that these are algebraic parameters. -/
theorem factors (hc : IsClosed E) (a : Equation E (μ.pt z)) (b : Equation (μ.hom ⁻¹' E) z)
    {φ : Y.ratPt → Cn d} {ψ : Z.ratPt → Cn n} (hφ : HolAt φ (μ.pt z)) (hψ : HolIsoAt ψ z)
    (ha : ∀ p, a.evalFn p = ∏ i, φ p i) (hb : ∀ p, b.evalFn p = ∏ j, ψ p j) :
    ∃ (u : Fin d → Z.ratPt → ℂ) (e : Fin d → Fin n → ℕ),
      (∀ i, HolAt (u i) z) ∧ (∀ i, u i z ≠ 0) ∧
      ∀ᶠ p in 𝓝 z, ∀ i, φ (μ.pt p) i = u i p * ∏ j, ψ p j ^ e i j := by
  obtain ⟨N,v,hv,he⟩ := divisible hc a b
  have ht (i : Fin d) : HolAt (fun p => φ (μ.pt p) i) z := (hφ.apply i).comp (μ.regAt_pt z)
  have h (i : Fin d) := factor_coord hψ (ht i)
    ((RegAt.prod (s := Finset.univ.erase i) (fun j _ => ht j)).mul hv) N (by
      filter_upwards [he] with p hp
      rw [ha,hb] at hp
      rw [← mul_assoc,Finset.mul_prod_erase _ (φ (μ.pt p)) (Finset.mem_univ i)]
      exact hp)
  choose u e hu hn eq using h
  exact ⟨u,e,hu,hn,eventually_all.mpr eq⟩

private def L (a : ℝ) := 1 + |Real.log a|
private theorem L_one (a : ℝ) : 1 ≤ L a := le_add_of_nonneg_right (abs_nonneg _)
private theorem L_pos (a : ℝ) : 0 < L a := zero_lt_one.trans_le (L_one a)

private theorem L_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : L (a*b) ≤ L a * L b := by
  unfold L
  rw [Real.log_mul ha hb]
  nlinarith [abs_add_le (Real.log a) (Real.log b),mul_nonneg (abs_nonneg (Real.log a)) (abs_nonneg (Real.log b))]

private theorem L_prod (e : Fin n → ℕ) (y : Cn n) (hy : ∀ j, y j ≠ 0) :
    L (∏ j, ‖y j‖ ^ e j) ≤ ∏ j, L ‖y j‖ ^ e j := by
  have hl (j : Fin n) (a : ℕ) : L (‖y j‖ ^ a) ≤ L ‖y j‖ ^ a := by
    induction a with
    | zero => simp [L]
    | succ k ih =>
      rw [pow_succ,pow_succ]
      have h := norm_ne_zero_iff.mpr (hy j)
      exact (L_mul (pow_ne_zero k h) h).trans (mul_le_mul_of_nonneg_right ih (L_pos _).le)
  suffices ∀ s : Finset (Fin n), L (∏ j ∈ s, ‖y j‖ ^ e j) ≤ ∏ j ∈ s, L ‖y j‖ ^ e j from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [L]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj]
    have h (k : Fin n) := pow_ne_zero (e k) (norm_ne_zero_iff.mpr (hy k))
    exact (L_mul (h j) (Finset.prod_ne_zero_iff.mpr (fun i _ => h i))).trans
      (mul_le_mul (hl j _) ih (L_pos _).le ((L_pos _).le.trans (hl j _)))

private theorem one_bound (e : Fin n → ℕ) (y : Cn n) (hy : ∀ j, y j ≠ 0)
    {u : ℂ} (hu : u ≠ 0) (α k : ℝ) :
    ‖u * ∏ j, y j ^ e j‖ ^ α * L ‖u * ∏ j, y j ^ e j‖ ^ k ≤
      (‖u‖ ^ α * L ‖u‖ ^ |k|) * ∏ j, ‖y j‖ ^ ((e j : ℝ) * α) * L ‖y j‖ ^ ((e j : ℝ) * |k|) := by
  simp only [norm_mul,norm_prod,norm_pow,Finset.prod_mul_distrib]
  have ht (j : Fin n) : 0 < ‖y j‖ ^ e j := pow_pos (norm_pos_iff.mpr (hy j)) _
  have hp := Finset.prod_pos (s := Finset.univ) (fun j _ => ht j)
  have hl := (L_mul (norm_ne_zero_iff.mpr hu) hp.ne').trans
    (mul_le_mul_of_nonneg_left (L_prod e y hy) (L_pos _).le)
  have he := (Real.rpow_le_rpow_of_exponent_le (L_one _) (le_abs_self k)).trans
    (Real.rpow_le_rpow (L_pos _).le hl (abs_nonneg k))
  have hq := Finset.prod_pos (s := Finset.univ) (fun j _ => pow_pos (L_pos ‖y j‖) (e j))
  rw [Real.mul_rpow (L_pos _).le hq.le,← Real.finsetProd_rpow _ _
    (fun j _ => (pow_pos (L_pos ‖y j‖) (e j)).le)] at he
  rw [Real.mul_rpow (norm_nonneg _) hp.le,← Real.finsetProd_rpow _ _ (fun j _ => (ht j).le)]
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (ht j).le _)))).trans_eq ?_
  simp_rw [Real.rpow_natCast_mul (norm_nonneg _),Real.rpow_natCast_mul (L_pos _).le]
  ring

/-- The same multiplicity matrix transforms both signed power vectors. -/
def weights (e : Fin d → Fin n → ℕ) (α : Fin d → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, (e i j : ℝ) * α i

private theorem all_bound (e : Fin d → Fin n → ℕ) (y : Cn n) (hy : ∀ j, y j ≠ 0)
    {u : Fin d → ℂ} (hu : ∀ i, u i ≠ 0) (α k : Fin d → ℝ) :
    logFrameSize α k (fun i => u i * ∏ j, y j ^ e i j) ≤
      logFrameSize α (fun i => |k i|) u * logFrameSize (weights e α) (weights e (fun i => |k i|)) y := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (L_pos _).le _))
    (fun i _ => one_bound (e i) y hy (hu i) (α i) (k i))
  conv at h => rhs; rw [Finset.prod_mul_distrib,Finset.prod_comm]
  refine h.trans_eq (congrArg (fun r => logFrameSize α (fun i => |k i|) u * r) ?_)
  apply Finset.prod_congr rfl
  intro j _
  change _ = ‖y j‖ ^ (∑ i, (e i j : ℝ) * α i) * L ‖y j‖ ^ (∑ i, (e i j : ℝ) * |k i|)
  rw [Real.rpow_sum_of_pos (norm_pos_iff.mpr (hy j)),Real.rpow_sum_of_pos (L_pos _),Finset.prod_mul_distrib]

private theorem size_nonneg (α k : Fin d → ℝ) (y : Cn d) : 0 ≤ logFrameSize α k y :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (L_pos _).le _)

private theorem bound {φ : Y.ratPt → Cn d} {ψ : Z.ratPt → Cn n}
    {u : Fin d → Z.ratPt → ℂ} {e : Fin d → Fin n → ℕ}
    (hc : IsClosed E) (b : Equation (μ.hom ⁻¹' E) z) (hb : ∀ p, b.evalFn p = ∏ j, ψ p j)
    (hu : ∀ i, HolAt (u i) z) (hn : ∀ i, u i z ≠ 0)
    (hf : ∀ᶠ p in 𝓝 z, ∀ i, φ (μ.pt p) i = u i p * ∏ j, ψ p j ^ e i j) (α k : Fin d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in punct (μ.hom ⁻¹' E) z,
      logFrameSize α k (φ (μ.pt p.val)) ≤
        C * logFrameSize (weights e α) (weights e (fun i => |k i|)) (ψ p.val) := by
  let U (p : Z.ratPt) := logFrameSize α (fun i => |k i|) (fun i => u i p)
  have ht : ContinuousAt U z := by
    unfold U logFrameSize
    apply tendsto_finsetProd
    intro i _
    have h := (hu i).continuousAt.norm
    have h' := norm_ne_zero_iff.mpr (hn i)
    exact (h.rpow_const (.inl h')).mul ((continuousAt_const.add (h.log h').abs).rpow_const (.inr (abs_nonneg _)))
  refine ⟨U z + 1,add_pos_of_nonneg_of_pos (size_nonneg _ _ _) one_pos,?_⟩
  have hu' : ∀ᶠ p in 𝓝 z, ∀ i, u i p ≠ 0 := eventually_all.mpr fun i => (hu i).continuousAt.eventually_ne (hn i)
  filter_upwards [(punct_nhds _ _).eventually hf,(punct_nhds _ _).eventually hu',
    (punct_nhds _ _).eventually (ht.tendsto.eventually_lt_const (lt_add_one _)),
    (punct_val _ _).eventually (b.pos (hc.preimage μ.hom.continuous))] with p hp hn' ht' hb'
  have hne (j : Fin n) : ψ p.val j ≠ 0 := by
    change 0 < b.radius p.val at hb'
    rw [b.radius_eq_prod_norm hb] at hb'
    exact norm_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hb'.ne' j (Finset.mem_univ j))
  rw [funext hp]
  exact (all_bound e (ψ p.val) hne (u := fun i => u i p.val) hn' α k).trans
    (mul_le_mul_of_nonneg_right ht'.le (size_nonneg _ _ _))
end PullGauge

namespace HolCocycle
open PullGauge
universe u v
variable {Y Z : SchFT ℂ} {E : Set Y.X} {I : Type u} {J : Type v}

/-- A pullback of the actual system of transition functions. -/
def pullAlong {X X' : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace X'] [Plots X']
    (C : HolCocycle X I) (f : X' → X) (hf : ∀ x, HolAt f x) : HolCocycle X' I where
  domain i := f ⁻¹' C.domain i
  opened i := (C.opened i).preimage (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
  cover x := C.cover (f x)
  factor i j := C.factor i j ∘ f
  hol i j x hi hj := (C.hol i j (f x) hi hj).comp (hf x)
  ne i j x hi hj := C.ne i j (f x) hi hj
  cocycle i j k x hi hj hk := C.cocycle i j k (f x) hi hj hk

theorem hol_restrict (μ : Z ⟶ Y) (E : Set Y.X) (p : Off (μ.hom ⁻¹' E)) :
    HolAt (restrictMap μ E) p := regAt_subtype.mpr ((μ.regAt_pt p.val).comp regAt_subtype_val)

/-- Ordinary log gauges pull back to the full reduced inverse divisor.
Both real weights and arbitrary real logarithmic exponents are allowed. -/
theorem HasLogGauge.pull_full {C : HolCocycle (Off E) I} {m : I → Off E → ℝ}
    (hg : C.HasLogGauge m) (hc : IsClosed E) (μ : Z ⟶ Y) (hs : SNC Z.π (μ.hom ⁻¹' E)) :
    (C.pullAlong (restrictMap μ E) (hol_restrict μ E)).HasLogGauge
      (fun i => m i ∘ restrictMap μ E) := by
  intro z hz
  obtain ⟨a,d,φ,c,l,α,k,t,A,B,hφ,ha,hA,hB,h⟩ := hg (μ.pt z) hz
  obtain ⟨b,n,ψ,hψ,hb⟩ := snc_log_equation hs z
  obtain ⟨u,e,hu,hn,hf⟩ := factors hc a b hφ hψ ha hb
  obtain ⟨A',hA',hl⟩ := bound hc b hb hu hn hf (fun i => -α i) k
  obtain ⟨B',hB',hr⟩ := bound hc b hb hu hn hf α t
  have neg : weights e (fun i => -α i) = fun j => -(weights e α j) := by
    funext j; simp [weights,Finset.sum_neg_distrib]
  rw [neg] at hl
  refine ⟨b,n,ψ,fun i => c i ∘ restrictMap μ E,l ∘ restrictMap μ E,weights e α,
    weights e (fun i => |k i|),weights e (fun i => |t i|),A*A',B*B',hψ.holAt,hb,
    mul_pos hA hA',mul_pos hB hB',?_⟩
  filter_upwards [(punct_map μ E z).eventually h,hl,hr] with p hp hl' hr'
  refine ⟨fun i hi => ⟨((hp.1 i hi).1.comp (hol_restrict μ E p)),(hp.1 i hi).2⟩,hp.2.1,?_,?_⟩
  · rw [mul_assoc]; exact hp.2.2.1.trans (mul_le_mul_of_nonneg_left hl' hA.le)
  · rw [mul_assoc]; exact hp.2.2.2.trans (mul_le_mul_of_nonneg_left hr' hB.le)

/-- Transfer by isometric mixed transition factors, not by treating a
pointwise choice of anchor as a holomorphic chart. -/
theorem HasLogGauge.change {C : HolCocycle (Off E) I} {B : HolCocycle (Off E) J}
    {m : I → Off E → ℝ} {w : J → Off E → ℝ} (hg : B.HasLogGauge w)
    (d : I → J → Off E → ℂ)
    (hol : ∀ i j p, p ∈ C.domain i → p ∈ B.domain j → HolAt (d i j) p)
    (ne : ∀ i j p, p ∈ C.domain i → p ∈ B.domain j → d i j p ≠ 0)
    (left : ∀ i k j p, p ∈ C.domain i → p ∈ C.domain k → p ∈ B.domain j →
      C.factor i k p * d k j p = d i j p)
    (right : ∀ i j k p, p ∈ C.domain i → p ∈ B.domain j → p ∈ B.domain k →
      d i j p * B.factor j k p = d i k p)
    (iso : ∀ i j p, p ∈ C.domain i → p ∈ B.domain j → m i p = ‖d i j p‖ ^ 2 * w j p) :
    C.HasLogGauge m := by
  intro y hy
  obtain ⟨a,n,φ,c,l,α,k,t,A,D,hφ,he,hA,hD,h⟩ := hg y hy
  rw [punct,away,eventually_comap,eventually_nhdsWithin_iff] at h
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp h
  have hp (p : Off E) (hv : p.val ∈ U) := hU hv p.property p rfl
  let c' (i : I) (p : Off E) := c (B.anchor p) p / d i (B.anchor p) p
  have eq (i : I) (j : J) (p : Off E) (hv : p.val ∈ U) (hi : p ∈ C.domain i)
      (hj : p ∈ B.domain j) : c' i p = c j p / d i j p := by
    have hm := B.mem_anchor p
    unfold c'
    rw [← (hp p hv).2.1 j _ hj hm,← right i j _ p hi hj hm]
    exact mul_div_mul_right _ _ (B.ne j _ p hj hm)
  refine ⟨a,n,φ,c',l,α,k,t,A,D,hφ,he,hA,hD,?_⟩
  filter_upwards [(punct_nhds E y).eventually (ho.eventually_mem hu)] with p hv
  have hm := B.mem_anchor p
  obtain ⟨hc,hn,hl⟩ := (hp p hv).1 _ hm
  refine ⟨fun i hi => ⟨?_,div_ne_zero hn (ne i _ p hi hm),?_⟩,fun i j hi hj => ?_,(hp p hv).2.2⟩
  · apply (hc.div (hol i _ p hi hm) (ne i _ p hi hm)).congr
    filter_upwards [(C.opened i).eventually_mem hi,(B.opened _).eventually_mem hm,
      continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hv)] with q hq hq' hv'
    exact (eq i _ q hv' hq hq').symm
  · unfold c'
    rw [hl,iso i _ p hi hm,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),norm_div,
      ← mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (ne i _ p hi hm))]
  · unfold c'
    rw [← left i j _ p hi hj hm,div_mul_eq_div_div_swap,div_mul_cancel₀ _ (C.ne i j p hi hj)]

end HolCocycle
end Positive.Active.Deng

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1200000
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

open PolyDisc
open Metric LocalFrames
open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open GriffithsPatch
attribute [local instance] WindowCompletion.inc
variable (W : WindowCompletion P.O) {A : SchFT ℂ} {π : A ⟶ P.O} {m n : ℕ}
    (D : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "𝓒" => r.griffithsCocycle h D
local notation "𝓑" => baseCocycle h W
local notation "Ω" => Off D.boundary.divisor
attribute [local instance] SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 700000

local notation "E₁" => D.μ.hom ⁻¹' W.edge
local notation "Δ" => D.boundary.divisor
local notation "ι₁" => forgetOff (Y := D.Z) (E := E₁) D.boundary.subset
local notation "𝓙" => F.GriffithsPatch P.wholeRefinement

/-- The gauge upstairs is in the actual resolved Plücker charts, restricted
only in their domain to the full complement. No rationality, unipotence,
or separation of the different types of components is required. -/
theorem griffithsLogGauge_full (hg : BaseEstimate h W) :
    ((𝓒).pullAlong (ι₁) (fun _ => regAt_subtype.mpr regAt_subtype_val)).HasLogGauge
      (fun I p => I.metric p.val) := by
  have hb := HolCocycle.HasLogGauge.pull_full (C := 𝓑) (m := baseMetric h W) hg W.snc.isClosed D.μ D.full_snc
  have hi (I : 𝓘) (p : Off (E₁)) (hp : p.val ∈ I.domain) : D.w.pt (D.sheetInv p) ∈ I.domain := by
    rw [show D.w.pt (D.sheetInv p) = p.val from D.sheetInv_active p]; exact hp
  have hj (U : 𝓙) (p : Off (E₁)) (hp : restrictMap D.μ W.edge p ∈ (𝓑).domain U) :
      (D.v ≫ π).pt (D.sheetInv p) ∈ U.domain h := by
    apply (base_mem h W D U (D.sheetInv p)).mp
    rw [D.sheetInv_base]; exact hp
  apply hb.change (fun I U => I.mixedFactor U ∘ D.sheetInv)
  · intro I U p hp hq
    exact (I.hol_mixedFactor U (hi I p hp) (hj U p hq)).comp (D.sheetInvHol p)
  · intro I U p hp hq
    exact I.mixedFactor_ne U (hi I p hp) (hj U p hq)
  · intro I K U p hp hk hq
    have e := I.mixedFactor_resolved K U (hi I p hp) (hi K p hk) (hj U p hq)
    rw [show D.w.pt (D.sheetInv p) = p.val from D.sheetInv_active p] at e
    exact e
  · intro I U T p hp hq ht
    change I.mixedFactor U _ * (𝓑).factor U T (restrictMap D.μ W.edge p) = _
    rw [← D.sheetInv_base p,factor_baseOpen h W D U T _ (hj U p hq) (hj T p ht)]
    exact I.mixedFactor_sheet U T (hi I p hp) (hj U p hq) (hj T p ht)
  · intro I U p hp hq
    change I.metric p.val = _ * baseMetric h W U (restrictMap D.μ W.edge p)
    rw [← D.sheetInv_base p,metric_baseOpen h W D]
    have e := I.mixedFactor_metric U (hi I p hp) (hj U p hq)
    rw [show D.w.pt (D.sheetInv p) = p.val from D.sheetInv_active p] at e
    exact e

#print axioms Deng.PullGauge.factors
#print axioms Deng.HolCocycle.HasLogGauge.pull_full
#print axioms griffithsLogGauge_full
end SelectedFrame.Restriction
end Positive.Active
end
