import CentralVariation

/-!
# The induced polarization in Lemma 4.1

The constant Hermitian pairing on endomorphisms is the trace pairing using
the adjoint for the original, possibly indefinite form. On a positive flag we
compute this trace using finite orthogonal expansions of its graded pieces.
-/
noncomputable section
open Filter Topology Set Module
open scoped ComplexConjugate
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading Positive.HodgeAdapter
namespace Q478.Twelve.CentralPolarization

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V}

section Expansion

omit [FiniteDimensional ℂ V] in
private theorem real_self (M : Model V) (v : V) : ((M.h v v).re : ℂ) = M.h v v := by
  have h : conj (M.h v v) = M.h v v := M.symm.eq v v
  exact Complex.conj_eq_iff_re.mp h

private def wt (M : Model V) (v : V) : ℝ := (M.h v v).re⁻¹

/-- A finite orthogonal expansion within any definite subspace. -/
private theorem expansion (W : Submodule ℂ V) (h : ∀ v ∈ W, v ≠ 0 → (M.h v v).re ≠ 0) :
    ∃ s : Finset V, (∀ w ∈ s, w ∈ W ∧ w ≠ 0) ∧
      ∀ v ∈ W, ∑ w ∈ s, ((wt M w : ℂ) * M.h w v) • w = v := by
  classical
  induction hwf : finrank ℂ W using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases hz : ∀ v ∈ W, v = 0
    · exact ⟨∅, by simp, fun v hv ↦ by simp [hz v hv]⟩
    push Not at hz
    obtain ⟨w, hw, hw0⟩ := hz
    have hn := h w hw hw0
    have hww : M.h w w ≠ 0 := fun he ↦ hn (by rw [he]; rfl)
    let K := W ⊓ LinearMap.ker (M.h w)
    have hk : K < W := lt_of_le_not_ge inf_le_left fun e ↦ hww (e hw).2
    obtain ⟨s, hs, he⟩ := ih _ (by rw [← hwf]; exact Submodule.finrank_lt_finrank_of_lt hk) K (fun v hv ↦ h v hv.1) rfl
    have hws : w ∉ s := fun e ↦ hww (hs w e).1.2
    refine ⟨insert w s, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | h'
      · exact ⟨hw, hw0⟩
      · exact ⟨(hs v h').1.1, (hs v h').2⟩
    intro v hv
    let c := (wt M w : ℂ) * M.h w v
    have hv' : v - c • w ∈ K := by
      refine ⟨sub_mem hv (W.smul_mem _ hw), ?_⟩
      change M.h w (v - c • w) = 0
      rw [map_sub, map_smul, smul_eq_mul]
      simp only [c, wt, Complex.ofReal_inv, real_self]
      field_simp
      ring
    rw [Finset.sum_insert hws]
    change c • w + _ = v
    have hu : (∑ u ∈ s, ((wt M u : ℂ) * M.h u v) • u) = v - c • w := by
      refine Eq.trans (Finset.sum_congr rfl ?_) (he _ hv')
      intro u hu
      have hw' : M.h u w = 0 := M.symm.eq_iff.mp (hs u hu).1.2
      rw [map_sub, map_smul, hw', smul_zero, sub_zero]
    rw [hu, add_sub_cancel]

private theorem resolutions (F : Flag M) :
    ∃ s : ℤ → Finset V,
    (∀ i, ∀ w ∈ s i, w ∈ F.grade i ∧ w ≠ 0) ∧
    ∀ v, ∑ i ∈ M.steps, ∑ w ∈ s i, ((wt M w : ℂ) * M.h w v) • w = v := by
  have hn : ∀ i, ∀ v ∈ F.grade i, v ≠ 0 → (M.h v v).re ≠ 0 := by
    intro i v hv hv' hz
    have h := F.grade_pos hv hv'
    rw [hz, mul_zero] at h
    exact lt_irrefl _ h
  choose s hm hs using fun i ↦ expansion (M := M) (F.grade i) (hn i)
  refine ⟨s, hm, fun v ↦ Eq.trans (Finset.sum_congr rfl ?_) (F.sum_Q v)⟩
  intro i _
  refine Eq.trans (Finset.sum_congr rfl ?_) (hs i _ (F.Q_mem i v))
  intro w hw
  rw [F.h_Q _ (hm i w hw).1]

/-- Adjoint in the original, possibly indefinite, Hermitian model. -/
def adj (M : Model V) (T : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  (M.adjoint T.toContinuousLinearMap).toLinearMap

theorem adj_h (M : Model V) (T : V →ₗ[ℂ] V) (x y : V) :
    M.h (adj M T x) y = M.h x (T y) := M.adjoint_h T.toContinuousLinearMap x y

/-- This form is independent of the moving filtration. -/
def pair (M : Model V) (T S : V →ₗ[ℂ] V) : ℂ :=
  LinearMap.trace ℂ V ((adj M T).comp S)

private theorem trace_formula (F : Flag M) :
    ∃ s : ℤ → Finset V,
    (∀ i, ∀ w ∈ s i, w ∈ F.grade i ∧ w ≠ 0) ∧
    (∀ v, ∑ i ∈ M.steps, ∑ w ∈ s i, ((wt M w : ℂ) * M.h w v) • w = v) ∧
    ∀ T S, pair M T S = ∑ i ∈ M.steps, ∑ w ∈ s i, (wt M w : ℂ) * M.h (T w) (S w) := by
  obtain ⟨s, hm, hs⟩ := resolutions F
  refine ⟨s, hm, hs, fun T S ↦ ?_⟩
  let L := (adj M T).comp S
  have he : L = ∑ i ∈ M.steps, ∑ w ∈ s i, (wt M w : ℂ) • (M.h w).smulRight (L w) := by
    ext v
    have hh := congrArg L (hs v)
    simp only [map_sum, map_smul, mul_smul] at hh
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply] using hh.symm
  have he' := congrArg (LinearMap.trace ℂ V) he
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.trace_smulRight] at he'
  refine he'.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_)
  have h' : M.h w (L w) = M.h (T w) (S w) := by
    rw [← M.symm.eq (L w) w, show L w = adj M T (S w) from rfl, adj_h, M.symm.eq]
  rw [h']

end Expansion

section Degree

/-- Homogeneity in the original Hodge decomposition. -/
def OfDegree (F : Flag M) (d : ℤ) (T : V →ₗ[ℂ] V) : Prop :=
  ∀ i v, v ∈ F.grade i → T v ∈ F.grade (i + d)

omit [FiniteDimensional ℂ V] in
private theorem orth (F : Flag M) {i j : ℤ} (hij : i ≠ j) {v w : V}
    (hv : v ∈ F.grade i) (hw : w ∈ F.grade j) : M.h v w = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact M.symm.eq_iff.mp (hv.2 _ (F.pos.anti (show i + 1 ≤ j by omega) hw.1))
  · exact hw.2 _ (F.pos.anti (show j + 1 ≤ i by omega) hv.1)

theorem pair_symm (F : Flag M) (T S : V →ₗ[ℂ] V) :
    conj (pair M T S) = pair M S T := by
  obtain ⟨s, _, _, h⟩ := trace_formula F
  rw [h, h S T]
  simp only [map_sum, map_mul, Complex.conj_ofReal, M.symm.eq]

/-- Different degrees are orthogonal for the fixed trace form. -/
theorem pair_orth {F : Flag M} {a b : ℤ} {T S : V →ₗ[ℂ] V} (hab : a ≠ b)
    (hT : OfDegree F a T) (hS : OfDegree F b S) : pair M T S = 0 := by
  obtain ⟨s, hm, _, h⟩ := trace_formula F
  rw [h]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun w hw ↦ ?_
  have hw' := (hm i w hw).1
  rw [orth F (show i + a ≠ i + b by omega) (hT i w hw') (hS i w hw'), mul_zero]

omit [FiniteDimensional ℂ V] in
private theorem signed_term (M : Model V) (i d : ℤ) (v w : V) :
    sg d * (wt M w * (M.h v v).re) =
    (sg i * (M.h w w).re)⁻¹ * (sg (i+d) * (M.h v v).re) := by
  have h : sg (i+d) = sg i * sg d := zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) i d
  rw [h]
  rcases sg_eq i with hi | hi <;> rw [hi] <;> simp [wt] <;> ring

/-- The induced form has the sign `(-1)^d` on degree `d`, including negative degrees. -/
theorem pair_pos {F : Flag M} {d : ℤ} {T : V →ₗ[ℂ] V}
    (hT : OfDegree F d T) (hn : T ≠ 0) : 0 < sg d * (pair M T T).re := by
  obtain ⟨s, hm, hs, h⟩ := trace_formula F
  have hex : ∃ i ∈ M.steps, ∃ w ∈ s i, T w ≠ 0 := by
    by_contra! hz
    apply hn
    ext v
    have he := congrArg T (hs v)
    simp only [map_sum, map_smul] at he
    rw [← he]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun w hw ↦ ?_
    rw [hz i hi w hw, smul_zero]
  rw [h]
  simp only [Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
  have nn (i : ℤ) (w : V) (hw : w ∈ s i) :
      0 ≤ sg d * (wt M w * (M.h (T w) (T w)).re) := by
    obtain ⟨h1, h2⟩ := hm i w hw
    rw [signed_term M i]
    exact mul_nonneg (inv_pos.mpr (F.grade_pos h1 h2)).le (F.grade_nonneg (hT i w h1))
  obtain ⟨i, hi, w, hw, ht⟩ := hex
  refine Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg (nn j))
    ⟨i, hi, Finset.sum_pos' (nn i) ⟨w, hw, ?_⟩⟩
  obtain ⟨h1, h2⟩ := hm i w hw
  rw [signed_term M i]
  exact mul_pos (inv_pos.mpr (F.grade_pos h1 h2)) (F.grade_pos (hT i w h1) ht)

end Degree

section Form

private theorem adj_add (M : Model V) (T S : V →ₗ[ℂ] V) :
    adj M (T + S) = adj M T + adj M S := by
  ext x
  apply M.ext_left
  intro y
  simp only [LinearMap.add_apply, adj_h, map_add]

private theorem adj_smul (M : Model V) (c : ℂ) (T : V →ₗ[ℂ] V) :
    adj M (c • T) = conj c • adj M T := by
  ext x
  apply M.ext_left
  intro y
  simp only [LinearMap.smul_apply, adj_h, map_smul, map_smulₛₗ, starRingEnd_self_apply]

variable {C : Type} [AddCommGroup C] [Module ℂ C] {H : Set (V →ₗ[ℂ] V)}

/-- The restriction of the same form in any fixed flat coordinates. -/
def centralForm (M : Model V) (e : C ≃ₗ[ℂ] commutant H) : C →ₗ⋆[ℂ] C →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦ pair M (e u).val (e v).val
      map_add' := by
        intro v w
        simp only [map_add, Submodule.coe_add, pair, LinearMap.comp_add]
      map_smul' := by
        intro c v
        simp only [map_smul, Submodule.coe_smul, pair, LinearMap.comp_smul, RingHom.id_apply] }
  map_add' := by
    intro u v
    ext w
    change pair M (e (u + v)).val (e w).val = pair M (e u).val (e w).val + pair M (e v).val (e w).val
    simp only [map_add, Submodule.coe_add, pair, adj_add, LinearMap.add_comp]
  map_smul' := by
    intro c u
    ext w
    change pair M (e (c • u)).val (e w).val = conj c • pair M (e u).val (e w).val
    simp only [map_smul, Submodule.coe_smul, pair, adj_smul, LinearMap.smul_comp]

end Form

section Polarization

variable {C : Type} [AddCommGroup C] [Module ℂ C]
  {q : C →ₗ⋆[ℂ] C →ₗ[ℂ] ℂ} {D : HodgeGrading ℂ C}

/-- The algebraic polarization conditions for the complex weight-zero grading.
Nondegeneracy, including on every filtration step, follows below. -/
structure Polarizes (q : C →ₗ⋆[ℂ] C →ₗ[ℂ] ℂ) (D : HodgeGrading ℂ C) : Prop where
  symm : q.IsSymm
  orth : ∀ {i j : ℤ}, i ≠ j → ∀ {u v : C}, u ∈ D.piece i → v ∈ D.piece j → q u v = 0
  pos : ∀ {i : ℤ} {v : C}, v ∈ D.piece i → v ≠ 0 → 0 < sg i * (q v v).re

/-- No polarization on the commutant is assumed. The stabilizers only need
preserve the graded pieces, and need not be invertible for this statement. -/
theorem central_polarizes {H : Set (V →ₗ[ℂ] V)} (F : Flag M) (e : C ≃ₗ[ℂ] commutant H)
    (hp : ∀ g ∈ H, ∀ p v, v ∈ (grading F).piece p → g v ∈ (grading F).piece p) :
    Polarizes (centralForm M e) (PeriodHodge.pullGrading e ((grading F).centralGrading hp)) where
  symm := ⟨fun u v ↦ pair_symm F (e u).val (e v).val⟩
  orth := by
    intro i j hij u v hu hv
    exact pair_orth (F := F) (T := (e u).val) (S := (e v).val) hij hu hv
  pos := by
    intro i v hv hn
    refine pair_pos (F := F) (T := (e v).val) hv (fun hz ↦ hn (e.injective ?_))
    rw [map_zero]
    exact Subtype.ext hz

namespace Polarizes

variable [FiniteDimensional ℂ C] (h : Polarizes q D)
include h

omit [FiniteDimensional ℂ C] in
private theorem proj_zero {s : Finset ℤ} {v : C} (hs : ∑ i ∈ s, D.proj i v = v)
    {i : ℤ} (hi : i ∈ s) (hv : q (D.proj i v) v = 0) : D.proj i v = 0 := by
  by_contra hn
  have hpos := h.pos (D.proj_mem i v) hn
  have he : q (D.proj i v) (D.proj i v) = 0 := by
    have he' := congrArg (q (D.proj i v)) hs
    rw [map_sum, hv, Finset.sum_eq_single_of_mem i hi] at he'
    · exact he'
    · exact fun j _ hj ↦ h.orth hj.symm (D.proj_mem i v) (D.proj_mem j v)
  simp [he] at hpos

/-- Every filtration step is nondegenerate for the restricted Hermitian form. -/
theorem step_nondeg {p : ℤ} {v : C} (hv : v ∈ D.step p)
    (hz : ∀ w ∈ D.step p, q w v = 0) : v = 0 := by
  obtain ⟨s, hs⟩ := D.sum_proj
  refine (hs v).symm.trans (Finset.sum_eq_zero fun i hi ↦ ?_)
  rcases lt_or_ge i p with hi' | hi'
  · exact D.proj_below hi' hv
  exact h.proj_zero (hs v) hi (hz _ (D.piece_le_step hi' (D.proj_mem i v)))

theorem nondeg : q.SeparatingRight := by
  intro v hv
  obtain ⟨s, hs⟩ := D.sum_proj
  exact (hs v).symm.trans (Finset.sum_eq_zero fun _ hi ↦ h.proj_zero (hs v) hi (hv _))

/-- The flag and the form recover exactly the original graded pieces. -/
theorem grade_eq (p : ℤ) : D.step p ⊓ (D.step (p + 1)).orthogonalBilin q = D.piece p := by
  apply le_antisymm
  · intro v hv
    obtain ⟨s, hs⟩ := D.sum_proj
    rw [← hs v]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rcases lt_trichotomy i p with hl | rfl | hg
    · rw [D.proj_below hl hv.1]; exact zero_mem _
    · exact D.proj_mem _ _
    · have hz := h.proj_zero (hs v) hi (hv.2 _ (D.piece_le_step (by omega) (D.proj_mem i v)))
      rw [hz]; exact zero_mem _
  · intro v hv
    refine ⟨D.piece_le_step le_rfl hv, fun w hw ↦ ?_⟩
    have he : D.step (p+1) ≤ LinearMap.ker (q v) :=
      iSup₂_le fun i hi u hu ↦ h.orth (by omega : p ≠ i) hv hu
    exact h.symm.eq_iff.mp (he hw)

end Polarizes
end Polarization

section Transport
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {N : Model W}

/-- Conjugation by an isometric change of lift preserves the trace form,
even when the source and target coordinates are different. -/
theorem pair_conj (g : V ≃ₗ[ℂ] W) (hg : ∀ u v, N.h (g u) (g v) = M.h u v)
    (T S : V →ₗ[ℂ] V) : pair N (g.conj T) (g.conj S) = pair M T S := by
  have ha : adj N (g.conj T) = g.conj (adj M T) := by
    ext x
    apply N.ext_left
    intro y
    obtain ⟨u, rfl⟩ := g.surjective x
    obtain ⟨v, rfl⟩ := g.surjective y
    rw [adj_h, LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply,
      g.symm_apply_apply, g.symm_apply_apply, hg, hg, adj_h]
  unfold pair
  rw [ha, ← LinearEquiv.conj_comp, LinearMap.trace_conj']

end Transport

section CentralModel
variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
  {H : Set (V →ₗ[ℂ] V)} (e : C ≃ₗ[ℂ] commutant H) (F : Flag M)
  (hp : ∀ g ∈ H, ∀ p v, v ∈ (grading F).piece p → g v ∈ (grading F).piece p)

/-- A local marked model. A finite basis supplies a discrete spanning marking
for the chart only. No invariance of this auxiliary basis is needed or asserted.
The form itself is independent of the starting flag. -/
def centralModel : Model C where
  h := centralForm M e
  symm := (central_polarizes F e hp).symm
  nondeg := (central_polarizes F e hp).nondeg
  Λ := Set.range (finBasis ℂ C)
  spans := (finBasis ℂ C).span_eq
  closed := (Set.finite_range _).isClosed
  discrete := (Set.finite_range _).isDiscrete
  lo := M.lo - M.hi
  hi := M.hi - M.lo
  le := by have := M.le; omega

/-- Positivity in the upstream sense, for every flag preserved by the same
operators, in one fixed model and with explicit bounds on the indices. -/
theorem central_positive (G : Flag M)
    (hG : ∀ g ∈ H, ∀ p v, v ∈ (grading G).piece p → g v ∈ (grading G).piece p) :
    (centralModel e F hp).Positive (centralFil e G.fil) := by
  let D := PeriodHodge.pullGrading e ((grading G).centralGrading hG)
  have he : D.step = centralFil e G.fil := by
    funext r
    unfold D
    rw [CentralVariation.pull_step, centralGrading_step, grading_step, ← Submodule.comap_comp]
    rfl
  refine ⟨he ▸ D.step_antitone, ?_, ?_, ?_⟩
  · apply top_unique
    intro T _ p x hx
    change (e T).val x ∈ G.fil (p + (M.lo - M.hi))
    by_cases hl : p ≤ M.hi
    · exact G.pos.anti (by omega : p + (M.lo - M.hi) ≤ M.lo) (by rw [G.pos.top]; trivial)
    · have hz := G.pos.anti (by omega : M.hi + 1 ≤ p) hx
      rw [G.pos.bot, Submodule.mem_bot] at hz
      rw [hz, map_zero]; exact zero_mem _
  · apply bot_unique
    intro T hT
    change T = 0
    apply e.injective
    rw [map_zero]
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have hv := hT M.lo v (by rw [G.pos.top]; trivial)
    change (e T).val v ∈ G.fil (M.lo + (M.hi - M.lo + 1)) at hv
    rw [show M.lo + (M.hi - M.lo + 1) = M.hi + 1 by omega, G.pos.bot] at hv
    exact hv
  · intro p v hv hn hz
    have hc := central_polarizes G e hG
    refine hc.pos (i := p) ?_ hn
    rw [← hc.grade_eq]
    change v ∈ D.step p ⊓ (D.step (p+1)).orthogonalBilin (centralForm M e)
    rw [he]
    exact ⟨hv, hz⟩

end CentralModel

section Germ
open CentralVariation
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {x : X} {f : X → Fil V} {obs : X → Set (Fil V)} {U : Set X} {H : Set (V →ₗ[ℂ] V)}

/-- Stabilizer of the germ. At first, each element can have its own neighborhood. -/
def germFixing (M : Model V) (f : X → Fil V) (x : X) : Set (V →ₗ[ℂ] V) :=
  {T | ∃ U ∈ 𝓝 x, T ∈ fixing M f U}

/-- A period lift supplies the whole local variation on the commutant. The
same form and the same marked model work on a neighborhood, including for
the comparison of infinitesimal kernels at every nearby point. -/
theorem polarized_lifts (h : M.Lifts obs f x) (hu : U ∈ 𝓝 x) (hH : H ⊆ fixing M f U) :
    let c := fun y ↦ centralFil (toCommutant H) (f y)
    ∃ N : Model (normedCommutant H), N.h = centralForm M (toCommutant H) ∧
      N.lo = M.lo - M.hi ∧ N.hi = M.hi - M.lo ∧
      N.Lifts (fun y ↦ N.orbit (c y)) c x ∧
      ∀ᶠ y in 𝓝 x, FlagFrameAt c y ∧ invisible c y = invisible f y ∧
        ∃ D : HodgeGrading ℂ (normedCommutant H), D.step = c y ∧ Polarizes N.h D := by
  let e := toCommutant H
  let c := fun y ↦ centralFil e (f y)
  have hp : ∀ᶠ y in 𝓝 x, M.Positive (f y) := h.mono fun _ hy ↦ hy.1
  obtain ⟨F, he, hF⟩ := fixed_flags hp hu hH
  let N := centralModel e (F x) (hF x)
  have hv : ∀ᶠ y in 𝓝 x, FlagFrameAt c y ∧ Horizontal c y ∧ invisible c y = invisible f y := by
    filter_upwards [h, hp.eventually_nhds, eventually_eventually_nhds.mpr hu] with y hy hy' hU
    exact positive_variation hH hU hy' hy.2.1
  refine ⟨N, rfl, rfl, rfl, ?_, ?_⟩
  · filter_upwards [hv, he] with y hy he'
    refine ⟨?_, hy.2.1, rfl⟩
    change N.Positive (centralFil e (f y))
    rw [he']
    exact central_positive e (F x) (hF x) (F y) (hF y)
  · filter_upwards [hv, he] with y hy he'
    refine ⟨hy.1, hy.2.2, _, ?_, central_polarizes (F y) e (hF y)⟩
    funext r
    rw [pull_step, central_step e hF, he']

omit [NormedSpace ℂ X] in
/-- Finite dimensionality makes all germ stabilizers simultaneous. Only a
finite spanning subset needs to be checked; no regularity of `f` is needed. -/
theorem germFixing_eq (M : Model V) (f : X → Fil V) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ germFixing M f x = fixing M f U := by
  let H := germFixing M f x
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ) H).mp
    (IsNoetherian.noetherian _)
  have hall : ∀ᶠ y in 𝓝 x, ∀ T ∈ s, T ∈ endStep (f y) 0 := by
    refine (s.eventually_all).mpr fun T hT ↦ ?_
    obtain ⟨U, hu, g, rfl, _, _, hf⟩ := hs hT
    filter_upwards [hu] with y hy
    intro p v hv
    rw [add_zero]
    exact (hf y hy p v).mpr hv
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hall
  refine ⟨U, ho, hx, Set.Subset.antisymm ?_ fun _ h ↦ ⟨U, ho.mem_nhds hx, h⟩⟩
  intro T hT
  have hall' (y : X) (hy : y ∈ U) : T ∈ endStep (f y) 0 := by
    have hle : Submodule.span ℂ H ≤ endStep (f y) 0 := by
      rw [he]
      exact Submodule.span_le.mpr fun t ht ↦ hU hy t ht
    exact hle (Submodule.subset_span hT)
  obtain ⟨_, _, g, rfl, hg, hl, _⟩ := hT
  refine ⟨g, rfl, hg, hl, fun y hy p v ↦ ?_⟩
  have hle : (f y p).map g.toLinearMap ≤ f y p := by
    rintro _ ⟨u, hu, rfl⟩
    simpa only [add_zero] using hall' y hy p u hu
  have heq := Submodule.eq_of_le_of_finrank_eq hle (g.submoduleMap (f y p)).finrank_eq.symm
  constructor
  · intro hv
    rw [← heq] at hv
    obtain ⟨u, hu, he'⟩ := hv
    exact g.injective he' ▸ hu
  · exact fun hv ↦ hle ⟨v, hv, rfl⟩

/-- Local complex polarized variation for the full stabilizer of an arbitrary
period germ. All claims are simultaneous on a neighborhood of the base point. -/
theorem germ_polarized_lifts (h : M.Lifts obs f x) :
    let H := germFixing M f x
    let c := fun y ↦ centralFil (toCommutant H) (f y)
    ∃ N : Model (normedCommutant H), N.h = centralForm M (toCommutant H) ∧
      N.lo = M.lo - M.hi ∧ N.hi = M.hi - M.lo ∧
      N.Lifts (fun y ↦ N.orbit (c y)) c x ∧
      ∀ᶠ y in 𝓝 x, FlagFrameAt c y ∧ invisible c y = invisible f y ∧
        ∃ D : HodgeGrading ℂ (normedCommutant H), D.step = c y ∧ Polarizes N.h D := by
  obtain ⟨U, ho, hx, he⟩ := germFixing_eq M f x
  exact polarized_lifts h (ho.mem_nhds hx) he.le

end Germ
end Q478.Twelve.CentralPolarization
