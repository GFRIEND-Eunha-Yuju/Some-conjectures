import DengRankMixed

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
namespace Higgs.Plucker.RankArbitrary
open Unipotent GeneralSNC RankDisk RankCross RankMixed Transverse BaseGauge
attribute [local instance] charsFintype

/-! # Moving metric and simultaneous primary summands

Conjugate the transition operators by a Hodge isometry at the *moving* centre.
In the resulting fixed Euclidean space they are uniformly bounded. Every
operator limit is unitary, even when the original transitions had Jordan blocks.
Generalized eigenvectors of bounded length can be passed to that same limit.
-/

open scoped InnerProductSpace
section Near
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}
open private push_horizontal from HiggsDiscGrowth

private theorem sq_tube (A : Flag M) {K : ℝ} (hK : 1 < K) :
    {B : Flag M | ∀ v, hodgeSq B v ≤ K * hodgeSq A v ∧ hodgeSq A v ≤ K * hodgeSq B v} ∈ 𝓝 A := by
  let : ProperSpace V := FiniteDimensional.proper ℂ _
  have hc : Continuous (fun p : Flag M × V ↦ hodgeSq A p.2) :=
    (continuous_hodgeSq (M := M)).comp (f := fun p : Flag M × V ↦ (A,p.2))
      (continuous_const.prodMk continuous_snd)
  have hd := continuous_hodgeSq (M := M)
  obtain ⟨U,W,ho,_,ha,hw,hu⟩ := generalized_tube_lemma (isCompact_singleton (x := A))
    (isCompact_sphere (0 : V) 1) ((isOpen_lt hd ((continuous_const (y := K)).mul hc)).inter
      (isOpen_lt hc ((continuous_const (y := K)).mul hd))) (by
        rintro ⟨B,v⟩ ⟨hB,hv⟩
        change B = A at hB
        subst B
        have hp := hodgeSq_pos A (show v ≠ 0 by intro h; simp [h] at hv)
        exact ⟨show hodgeSq A v < K * hodgeSq A v by nlinarith,
          show hodgeSq A v < K * hodgeSq A v by nlinarith⟩)
  filter_upwards [ho.mem_nhds (ha (Set.mem_singleton A))] with B hB v
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have hh : hodgeSq B (‖v‖⁻¹ • v) < K * hodgeSq A (‖v‖⁻¹ • v) ∧
      hodgeSq A (‖v‖⁻¹ • v) < K * hodgeSq B (‖v‖⁻¹ • v) :=
    hu (a := (B, ‖v‖⁻¹ • v)) ⟨hB,hw (by simp [norm_smul,hp.ne'])⟩
  simp only [hodgeSq_smul] at hh
  field_simp at hh
  exact ⟨hh.1.le,by simpa only [mul_comm K] using hh.2.le⟩

/-- One scale works for every centre, every horizontal map and every vector.
The auxiliary norm on `V` is used only for compactness at a fixed centre. -/
theorem relative_radius (M : Model V) {K : ℝ} (hK : 1 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : ℂ → Flag M) (x : ℂ) (R : ℝ),
      (∀ y, dist y x ≤ R → HAt F y) → ∀ y, dist y x ≤ R * δ → ∀ v,
        hodgeSq (F y) v ≤ K * hodgeSq (F x) v ∧ hodgeSq (F x) v ≤ K * hodgeSq (F y) v := by
  let shape (A : Flag M) : ↥M.steps → Fin (finrank ℂ V + 1) := fun i ↦
    ⟨finrank ℂ (A.grade i), Nat.lt_succ_of_le (A.grade i).finrank_le⟩
  have hc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k : Set.range shape,
      ∀ (F : ℂ → Flag M) (x : ℂ) (R : ℝ), shape (F x) = k.val →
      (∀ y, dist y x ≤ R → HAt F y) → ∀ y, dist y x ≤ R * δ → ∀ v,
        hodgeSq (F y) v ≤ K * hodgeSq (F x) v ∧ hodgeSq (F x) v ≤ K * hodgeSq (F y) v := by
    apply eventually_all.mpr
    rintro ⟨_,A,rfl⟩
    obtain ⟨d,hd,h⟩ := Flag.radius ℂ (sq_tube A hK)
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

end Near

section Compact
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private theorem iso_orthogonal {U : W →L[ℂ] W} {x y : ℂ}
    (iso : ∀ v, ‖U v‖ = ‖v‖) (hx : ‖x‖ = 1) (hxy : x ≠ y)
    {l k : ℕ} {v w : W} (hl : ((U - x • 1)^l) v = 0) (hk : ((U - y • 1)^k) w = 0) :
    ⟪v, w⟫_ℂ = 0 := by
  let e : W →ₗᵢ[ℂ] W := ⟨U.toLinearMap,iso⟩
  have hne : (starRingEnd ℂ) x * y ≠ 1 := by
    intro he
    have hm := congrArg (fun z : ℂ ↦ x * z) he
    rw [← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hx] at hm
    exact hxy (by simpa using hm.symm)
  induction l generalizing v w k with
  | zero => simp only [pow_zero,one_apply_eq_self] at hl; simp [hl]
  | succ l ih =>
    induction k generalizing w with
    | zero => simp only [pow_zero,one_apply_eq_self] at hk; simp [hk]
    | succ k jh =>
      let a := (U - x • 1) v
      let b := (U - y • 1) w
      have ha : ((U - x • 1) ^ l) a = 0 := by rw [pow_succ] at hl; exact hl
      have hb : ((U - y • 1) ^ k) b = 0 := by rw [pow_succ] at hk; exact hk
      have h₁ : ⟪a,b⟫_ℂ = 0 := ih ha hb
      have h₂ : ⟪a,w⟫_ℂ = 0 := ih ha hk
      have h₃ : ⟪v,b⟫_ℂ = 0 := jh hb
      have hv : U v = a + x • v := (sub_add_cancel (U v) (x • v)).symm
      have hw : U w = b + y • w := (sub_add_cancel (U w) (y • w)).symm
      have he : ⟪U v, U w⟫_ℂ = ⟪v,w⟫_ℂ := e.inner_map_map v w
      rw [hv,hw,inner_add_left,inner_add_right,inner_add_right,inner_smul_left,
        inner_smul_right,inner_smul_left,inner_smul_right,h₁,h₂,h₃] at he
      simp only [mul_zero,zero_add,← mul_assoc] at he
      exact (mul_eq_zero.mp (show ((starRingEnd ℂ) x * y - 1) * ⟪v,w⟫_ℂ = 0 by
        rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hne)

variable [FiniteDimensional ℂ W]

/-- Compactness is used only in a fixed Euclidean space. No diagonalization of
an individual transition, nor a uniform choice of its Jordan basis, is needed. -/
theorem almost_orthogonal (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {x y : ℂ} (hx : ‖x‖ = 1) (hxy : x ≠ y) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 < K ∧ ∀ U : W →L[ℂ] W,
      (∀ v, ‖U v‖^2 ≤ K * ‖v‖^2 ∧ ‖v‖^2 ≤ K * ‖U v‖^2) →
      ∀ v w : W, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ((U - x • 1)^d) v = 0 →
        ((U - y • 1)^d) w = 0 → ‖⟪v,w⟫_ℂ‖ ≤ ε := by
  let : ProperSpace W := FiniteDimensional.proper ℂ _
  let : ProperSpace (W →L[ℂ] W) := FiniteDimensional.proper ℂ _
  by_contra! h
  let a : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hu v w hv hw hvx hwy hb using fun n : ℕ ↦ h (a n) (by unfold a; simp; positivity)
  have hU (n : ℕ) : ‖U n‖ ≤ 2 := by
    refine (U n).opNorm_le_bound (by norm_num) fun z ↦ ?_
    have hk : a n ≤ 2 := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_self (by norm_num) (by simp)
      unfold a; linarith
    nlinarith [(hu n z).1,mul_le_mul_of_nonneg_right hk (sq_nonneg ‖z‖),norm_nonneg z]
  let seq := fun n ↦ (U n,v n,w n)
  have hc := (isCompact_closedBall (0 : W →L[ℂ] W) 2).prod
    ((isCompact_closedBall (0 : W) 1).prod (isCompact_closedBall (0 : W) 1))
  obtain ⟨⟨T,b,c⟩,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := seq) (fun n ↦ by
    exact ⟨by simpa [seq] using hU n,by simpa [seq] using hv n,by simpa [seq] using hw n⟩)
  have ht₁ : Tendsto (fun j ↦ U (φ j)) atTop (𝓝 T) := (continuous_fst.tendsto _).comp ht
  have ht₂ : Tendsto (fun j ↦ v (φ j)) atTop (𝓝 b) := (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp ht)
  have ht₃ : Tendsto (fun j ↦ w (φ j)) atTop (𝓝 c) := (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp ht)
  have ev {u : ℕ → W →L[ℂ] W} {v : ℕ → W} {A : W →L[ℂ] W} {z : W}
      (hu : Tendsto u atTop (𝓝 A)) (hv : Tendsto v atTop (𝓝 z)) :
      Tendsto (fun j ↦ u j (v j)) atTop (𝓝 (A z)) := by
    have hc : Continuous (fun p : (W →L[ℂ] W) × W ↦ p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hc.tendsto (A,z)).comp (hu.prodMk_nhds hv)
  have he (z : W) : ‖T z‖ = ‖z‖ := by
    have hz := (ev ht₁ (tendsto_const_nhds (x := z))).norm.pow 2
    have h₁ := le_of_tendsto_of_tendsto' hz ((ha.comp hφ.tendsto_atTop).mul
      (tendsto_const_nhds (x := ‖z‖^2))) (fun j ↦ (hu (φ j) z).1)
    have h₂ := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := ‖z‖^2))
      ((ha.comp hφ.tendsto_atTop).mul hz) (fun j ↦ (hu (φ j) z).2)
    nlinarith [norm_nonneg z,norm_nonneg (T z)]
  have hbx : ((T - x • 1)^d) b = 0 := tendsto_nhds_unique
    (ev ((ht₁.sub (tendsto_const_nhds (x := x • (1 : W →L[ℂ] W)))).pow d) ht₂)
    (tendsto_const_nhds.congr (fun j ↦ (hvx (φ j)).symm))
  have hcy : ((T - y • 1)^d) c = 0 := tendsto_nhds_unique
    (ev ((ht₁.sub (tendsto_const_nhds (x := y • (1 : W →L[ℂ] W)))).pow d) ht₃)
    (tendsto_const_nhds.congr (fun j ↦ (hwy (φ j)).symm))
  have ht₄ : Tendsto (fun j ↦ ⟪v (φ j),w (φ j)⟫_ℂ) atTop (𝓝 ⟪b,c⟫_ℂ) := ht₂.inner ht₃
  have hl : ε ≤ ‖⟪b,c⟫_ℂ‖ := ge_of_tendsto ht₄.norm
    (Eventually.of_forall fun j ↦ (hb (φ j)).le)
  rw [iso_orthogonal he hx hxy hbx hcy,norm_zero] at hl
  exact hε.not_ge hl
end Compact

section Moving
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}

/-- Near-isometry at a single centre (not an isometry between two fibres).
The depth threshold does not depend on the other coordinates. -/
theorem turn_comparison (M : Model V) {K : ℝ} (hK : 1 < K) :
    ∃ R₀ : ℝ, ∀ (c : ℝ) (F : ℂ → Flag M) (U : Module.End ℂ V),
      (∀ z : ℂ, c < z.re → HAt F z) →
      (∀ z : ℂ, c < z.re → ∀ v, hodgeNorm (F (z + Unipotent.turn)) (U v) =
        hodgeNorm (F z) v) → ∀ x : ℂ, R₀ ≤ (x.re-c)/2 → ∀ v,
        hodgeNorm (F x) (U v)^2 ≤ K * hodgeNorm (F x) v^2 ∧
        hodgeNorm (F x) v^2 ≤ K * hodgeNorm (F x) (U v)^2 := by
  obtain ⟨δ,hδ,h⟩ := relative_radius M hK
  refine ⟨‖Unipotent.turn‖ / δ + 1, ?_⟩
  intro c F U hf hu x hx v
  let R := (x.re-c)/2
  have hr : ‖Unipotent.turn‖ / δ < R := by unfold R; linarith only [hx]
  have hR := (div_nonneg (norm_nonneg _) hδ.le).trans_lt hr
  have hc : c < x.re := by unfold R at hR; linarith
  have hf' (z : ℂ) (hz : dist z x ≤ R) : HAt F z := by
    apply hf
    rw [dist_eq_norm] at hz
    have ha := (neg_le_abs (z-x).re).trans ((Complex.abs_re_le_norm _).trans hz)
    rw [Complex.sub_re] at ha; unfold R at ha; linarith only [hc,ha]
  have hd : dist (x + Unipotent.turn) x ≤ R * δ := by
    rw [dist_eq_norm,add_sub_cancel_left]; exact (div_le_iff₀ hδ).mp hr.le
  have hb := h F x R hf' _ hd (U v)
  rw [← hodgeNorm_sq,← hodgeNorm_sq,hu x hc] at hb
  exact hb.symm

omit [FiniteDimensional ℂ V] in
private theorem conjugate_power {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (e : V ≃ₗ[ℂ] W) (T : Module.End ℂ V) (U : W →L[ℂ] W)
    (h : ∀ v, U (e v) = e (T v)) (x : ℂ) (d : ℕ) (v : V) :
    ((U - x • 1)^d) (e v) = e (((T - x • 1)^d) v) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply]
    change (U - x • 1) (((U - x • 1)^d) (e v)) = _
    rw [ih]
    simp only [sub_apply,smul_apply,
      one_apply_eq_self,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply,h,map_sub,map_smul]

/-- Separation for the whole generalized eigenspaces, in any Hodge coordinates. -/
theorem primary_separation {x y : ℂ} (hx : ‖x‖ = 1) (hxy : x ≠ y) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 < K ∧ ∀ (A : Flag M) (U : Module.End ℂ V),
      (∀ v, hodgeNorm A (U v)^2 ≤ K * hodgeNorm A v^2 ∧
        hodgeNorm A v^2 ≤ K * hodgeNorm A (U v)^2) →
      ∀ e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d), (∀ v, ‖e v‖ = hodgeNorm A v) →
      ∀ v ∈ U.maxGenEigenspace x, ∀ w ∈ U.maxGenEigenspace y,
        ‖e v‖ ≤ 1 → ‖e w‖ ≤ 1 → ‖⟪e v,e w⟫_ℂ‖ ≤ ε := by
  obtain ⟨K,hK,h⟩ := almost_orthogonal (EuclideanSpace ℂ (Fin d)) hx hxy (finrank ℂ V) hε
  refine ⟨K,hK,?_⟩
  intro A U hu e he v hv w hw hv' hw'
  let T := (e.toLinearMap.comp (U.comp e.symm.toLinearMap)).toContinuousLinearMap
  have ht (u : V) : T (e u) = e (U u) := by simp [T]
  have ht' (u : EuclideanSpace ℂ (Fin d)) :
      ‖T u‖^2 ≤ K * ‖u‖^2 ∧ ‖u‖^2 ≤ K * ‖T u‖^2 := by
    obtain ⟨u,rfl⟩ := e.surjective u
    rw [ht,he,he]; exact hu u
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,Module.End.mem_genEigenspace_nat,
    LinearMap.mem_ker] at hv hw
  apply h T ht' _ _ hv' hw'
  · rw [conjugate_power e U T ht,hv,map_zero]
  · rw [conjugate_power e U T ht,hw,map_zero]
end Moving

section Estimate
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Test against a largest summand, after dividing all summands by its length. -/
private theorem unit_sum (u : ι → W) (i : ι) (hi : ‖u i‖ = 1)
    {ε : ℝ} (he : 0 < ε) (he' : Fintype.card ι * ε ≤ 1/2)
    (h : ∀ j, i ≠ j → ‖⟪u i,u j⟫_ℂ‖ ≤ ε) : 1 ≤ 2 * ‖∑ j, u j‖ := by
  let S := Finset.univ.erase i
  have ha : ‖∑ j ∈ S, ⟪u i,u j⟫_ℂ‖ ≤ 1/2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj ↦
      h j (Finset.mem_erase.mp hj).1.symm)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ S)) he.le).trans he'
  have hb := norm_inner_le_norm (𝕜 := ℂ) (u i) (∑ j, u j)
  rw [hi,one_mul,inner_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hb
  let t := ∑ j ∈ S, ⟪u i,u j⟫_ℂ
  have ht : ‖t + ⟪u i,u i⟫_ℂ‖ ≤ ‖∑ j, u j‖ := hb
  have hh : ‖⟪u i,u i⟫_ℂ‖ = 1 := by rw [inner_self_eq_norm_sq_to_K,hi]; simp
  have hl := norm_sub_le (t + ⟪u i,u i⟫_ℂ) t
  rw [add_sub_cancel_left,hh] at hl
  change ‖t‖ ≤ 1/2 at ha
  linarith only [ha,hl,ht]

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  {n : ℕ} {T : Fin n → Module.End ℂ B}

/-- A bound for every joint projection; no hypothesis on a filtered subspace. -/
theorem projection_bound (hc : ∀ i j, Commute (T i) (T j)) (e : B ≃ₗ[ℂ] W)
    {ε : ℝ} (he : 0 < ε) (he' : Fintype.card (Character T) * ε ≤ 1/2)
    (h : ∀ χ ψ : Character T, χ ≠ ψ → ∀ v ∈ block T χ, ∀ w ∈ block T ψ,
      ‖e v‖ ≤ 1 → ‖e w‖ ≤ 1 → ‖⟪e v,e w⟫_ℂ‖ ≤ ε)
    (χ : Character T) (v : B) : ‖e (component hc χ v : B)‖ ≤ 2 * ‖e v‖ := by
  let f (i : Character T) : B := component hc i v
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖e (f j)‖)
    ⟨χ,Finset.mem_univ χ⟩
  apply (hi χ (Finset.mem_univ _)).trans
  let r := ‖e (f i)‖
  by_cases hr : 0 < r
  · let a : ℂ := ↑r⁻¹
    let u (j : Character T) := e (a • f j)
    have ha : ‖a‖ = r⁻¹ := by simp [a,abs_of_pos hr]
    have hu (j) : ‖u j‖ ≤ 1 := by
      rw [show u j = a • e (f j) from map_smul e _ _,norm_smul,ha]
      exact (inv_mul_le_iff₀ hr).mpr (by rw [mul_one]; exact hi j (Finset.mem_univ _))
    have hui : ‖u i‖ = 1 := by
      rw [show u i = a • e (f i) from map_smul e _ _,norm_smul,ha]
      exact inv_mul_cancel₀ hr.ne'
    have hf (j) : a • f j ∈ block T j := (block T j).smul_mem a (component hc j v).property
    have ht := unit_sum u i hui he he' (fun j hj ↦ h i j hj _ (hf i) _ (hf j) (hu i) (hu j))
    have hs : ∑ j, u j = a • e v := by
      unfold u; rw [← map_sum,← Finset.smul_sum,show ∑ j, f j = v from sum_components hc v,map_smul]
    rw [hs,norm_smul,ha,mul_left_comm] at ht
    have hh := (le_inv_mul_iff₀ hr).mp ht
    rwa [mul_one] at hh
  · exact (le_of_not_gt hr).trans (by positivity)
end Estimate
end Higgs.Plucker.RankArbitrary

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
open Higgs.Plucker.Transverse Higgs.Plucker.RankDisk Higgs.Plucker.RankCross Higgs.Plucker.BaseGauge
namespace BoxMarking
variable {r h a} {n : ℕ} {i : Fin n} {axes : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
    (m : r.BoxMarking h a φ axes ρ s)
open Higgs.Plucker.RankArbitrary
open scoped InnerProductSpace
attribute [local instance] charsFintype

/-- On the actual logarithmic box each transition is nearly unitary in the
metric *at* the point, uniformly in all other degeneration rates. -/
theorem transition_near_isometry (i : Fin n) {K : ℝ} (hK : 1 < K) :
    ∀ᶠ y in 𝓝[sncBox axes ρ] (0 : Cn n), ∀ v,
      let A := m.q (logBranch axes y)
      hodgeNorm A (m.transition i v)^2 ≤ K * hodgeNorm A v^2 ∧
      hodgeNorm A v^2 ≤ K * hodgeNorm A (m.transition i v)^2 := by
  by_cases hi : i ∈ axes
  · obtain ⟨R₀,hR⟩ := turn_comparison (r.markedModel h a m.u) hK
    have ht : Tendsto (fun y : Cn n ↦ ‖y i‖) (𝓝[sncBox axes ρ] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using ((continuous_apply i : Continuous (fun y : Cn n ↦ y i)).norm.tendsto
          0).mono_left (nhdsWithin_le_nhds (s := sncBox axes ρ))
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact norm_pos_iff.mpr ((hy i).2 hi)
    have htop : Tendsto (fun y : Cn n ↦ -Real.log ‖y i‖) (𝓝[sncBox axes ρ] 0) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
    filter_upwards [self_mem_nhdsWithin,htop.eventually (eventually_ge_atTop
      (2 * R₀ - Real.log ρ))] with y hy hx
    let t (w : ℂ) := Function.update (logBranch axes y) i w
    have hm (w : ℂ) (hw : -Real.log ρ < w.re) : t w ∈ logBox axes ρ := by
      intro j; by_cases hj : j = i
      · subst j; simpa [t,logDomain,hi] using hw
      · unfold t; rw [Function.update_of_ne hj]; exact logBranch_mem hy j
    have ht' (w : ℂ) : AnalyticAt ℂ t w := by
      apply analyticAt_pi_iff.mpr
      intro j; by_cases hj : j = i
      · subst j; simp only [Function.update_self]; exact analyticAt_id
      · simp only [Function.update_of_ne hj]; exact analyticAt_const
    have hd (w : ℂ) (hw : -Real.log ρ < w.re) (v : Cn k) :
        hodgeNorm (m.q (t (w+Unipotent.turn))) (m.transition i v) = hodgeNorm (m.q (t w)) v := by
      have he : t (w+Unipotent.turn) = step i (t w) := by
        funext j; by_cases hj : j = i
        · subst j; simp [t]
        · simp [t,Function.update_of_ne hj,step_other hj]
      rw [he]; exact m.transition_isometry hi (hm w hw) v
    have hx' : R₀ ≤ ((logBranch axes y i).re - -Real.log ρ)/2 := by
      simp only [logBranch,ite_eq_left hi,Complex.neg_re,Complex.log_re]; linarith only [hx]
    have hb := hR (-Real.log ρ) (m.q ∘ t) (m.transition i)
      (fun w hw ↦ (m.horiz _ (hm w hw)).comp (ht' w)) hd _ hx'
    simpa only [Function.comp_apply,t,Function.update_eq_self] using hb
  · filter_upwards with y v
    rw [show m.transition i = 1 by simp [transition,hi],Module.End.one_apply]
    exact ⟨le_mul_of_one_le_left (sq_nonneg _) hK.le,le_mul_of_one_le_left (sq_nonneg _) hK.le⟩

/-- Simultaneously for all distinct joint characters, all unit-ball vectors,
and every choice of isometric coordinates at the moving centre. -/
theorem joint_asymptotic_orthogonality {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[sncBox axes ρ] (0 : Cn n), ∀ χ ψ : Character m.transition, χ ≠ ψ →
      ∀ e : Cn k ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k),
      (∀ u, ‖e u‖ = hodgeNorm (m.q (logBranch axes y)) u) →
      ∀ v ∈ block m.transition χ, ∀ w ∈ block m.transition ψ,
        ‖e v‖ ≤ 1 → ‖e w‖ ≤ 1 → ‖⟪e v,e w⟫_ℂ‖ ≤ ε := by
  apply eventually_all.mpr; intro χ
  apply eventually_all.mpr; intro ψ
  by_cases hne : χ = ψ
  · exact Eventually.of_forall fun _ h ↦ (h hne).elim
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show χ.val ≠ ψ.val from fun e ↦ hne (Subtype.ext e))
  obtain ⟨K,hK,h⟩ := primary_separation (M := r.markedModel h a m.u)
    (m.character_unit χ i) hi k hε
  filter_upwards [m.transition_near_isometry i hK] with y hy _ e he v hv w hw
  exact h _ _ hy e he v (block_le χ i hv) w (block_le ψ i hw)

/-- Uniform control in the moving Hodge norm, including nontrivial Jordan
blocks, irrational weights and points with arbitrarily unequal depths. -/
theorem joint_projection_bound :
    ∀ᶠ y in 𝓝[sncBox axes ρ] (0 : Cn n), ∀ χ : Character m.transition, ∀ v : Cn k,
      let A := m.q (logBranch axes y)
      hodgeNorm A (component m.commute χ v : Cn k) ≤ 2 * hodgeNorm A v := by
  let N : ℝ := Fintype.card (Character m.transition)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  let ε := 1 / (2 * (N + 1))
  have he : 0 < ε := by unfold ε; positivity
  have he' : N * ε ≤ 1/2 := by
    unfold ε; rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2 * (N + 1))]; linarith
  filter_upwards [m.joint_asymptotic_orthogonality he] with y hy χ v
  obtain ⟨e,heq⟩ := exists_hodge_coordinates (m.q (logBranch axes y)) (finrank_fin_fun ℂ)
  have hb := projection_bound m.commute e he he' (fun i j hij ↦ hy i j hij e heq) χ v
  rwa [heq,heq] at hb
end BoxMarking
end SelectedFrame.Restriction

#print axioms Higgs.Plucker.RankArbitrary.relative_radius
#print axioms Higgs.Plucker.RankArbitrary.almost_orthogonal
#print axioms Higgs.Plucker.RankArbitrary.turn_comparison
#print axioms Higgs.Plucker.RankArbitrary.primary_separation
#print axioms Higgs.Plucker.RankArbitrary.projection_bound
#print axioms SelectedFrame.Restriction.BoxMarking.transition_near_isometry
#print axioms SelectedFrame.Restriction.BoxMarking.joint_asymptotic_orthogonality
#print axioms SelectedFrame.Restriction.BoxMarking.joint_projection_bound
end Positive.Active
