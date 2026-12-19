import PMKerGram42
import TestFlagOrth

/-! Positivity and the orthogonal grading of the transported tensor filtration. -/
noncomputable section
open Module OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.TensorFlag43
open HodgeAdapter GraphReadChart GradeDet

variable {ι V W : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {M : Model V}
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)
variable (e : PiTensorProduct ℂ (fun _ : ι ↦ V) ≃ₗ[ℂ] W) (N : Model W) (B : Flag M)
    (hlo : N.lo = Fintype.card ι * M.lo) (hhi : N.hi = Fintype.card ι * M.hi)
    (hpair : ∀ (p : ℤ) (v w : PiTensorProduct ℂ (fun _ : ι ↦ V)), w ∈ (total ι B).piece p →
      inner ℂ (tensorHodgeCoords B ι v) (tensorHodgeCoords B ι w) =
        (sg p : ℂ) * N.h (e v) (e w))

omit [DecidableEq ι] [FiniteDimensional ℂ W] in
include hlo hhi in
private theorem support_bounds {p : ℤ} (hp : (total ι B).piece p ≠ ⊥) :
    N.lo ≤ p ∧ p ≤ N.hi := by
  rw [hlo, hhi]
  refine tensorWeightSpace_bounds (p := id) (U := (grading B).piece) (ι := ι) ?_ hp
  intro i hi
  apply Finset.mem_Icc.mp
  change i ∈ M.steps
  by_contra ho
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have he := Q_on_grade B i (show v ∈ B.grade i from hv)
  rw [B.Q_outside ho, ite_eq_left rfl] at he
  exact hn he.symm

include hpair

omit [FiniteDimensional ℂ W] in
/-- Pairing against a homogeneous tensor sees only the corresponding component. -/
private theorem pair_proj (p : ℤ) (v w : 𝕋) (hw : w ∈ (total ι B).piece p) :
    N.h (e v) (e w) = N.h (e ((total ι B).proj p v)) (e w) := by
  obtain ⟨s, x, hx, rfl⟩ := (total ι B).decompose v
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [(total ι B).proj_piece p q _ (hx q hq)]
  by_cases h : p = q
  · rw [ite_eq_left h]
  rw [ite_eq_right h, map_zero, map_zero, LinearMap.zero_apply]
  have hz := orth B (Ne.symm h) (hx q hq) hw
  rw [hpair p _ _ hw] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by simp [sg, zpow_ne_zero])

/-- The orthogonal complement of the next step in the current one is homogeneous.
For every higher degree we test with the actual projection in that degree. -/
private theorem homogeneous_of_orthogonal (p : ℤ) (v : 𝕋) (hv : v ∈ (total ι B).step p)
    (ho : ∀ w ∈ ((total ι B).step (p + 1)).map e.toLinearMap, N.h w (e v) = 0) :
    v ∈ (total ι B).piece p := by
  let : FiniteDimensional ℂ 𝕋 := e.symm.finiteDimensional
  obtain ⟨s, hs⟩ := (total ι B).sum_proj
  rw [← hs v]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  rcases lt_trichotomy q p with h | rfl | h
  · rw [(total ι B).proj_below h hv]
    exact zero_mem _
  · exact (total ι B).proj_mem _ _
  have hm := (total ι B).proj_mem q v
  have hz : N.h (e v) (e ((total ι B).proj q v)) = 0 := N.symm.eq_iff.mp
    (ho _ (Submodule.mem_map_of_mem ((total ι B).piece_le_step (show p+1 ≤ q by omega) hm)))
  rw [pair_proj e N B hpair q v _ hm] at hz
  have he := hpair q ((total ι B).proj q v) _ hm
  rw [hz, mul_zero] at he
  rw [(tensorHodgeCoords B ι).map_eq_zero_iff.mp (inner_self_eq_zero.mp he)]
  exact zero_mem _

include hlo hhi in
/-- Positivity of the actual convolution filtration transported along `e`. -/
theorem positive : N.Positive (fun p ↦ ((total ι B).step p).map e.toLinearMap) := by
  have bounds := fun {p : ℤ} (hp : (total ι B).piece p ≠ ⊥) ↦ support_bounds N B hlo hhi hp
  refine ⟨fun _ _ h ↦ Submodule.map_mono ((total ι B).step_antitone h), ?_, ?_, ?_⟩
  · have ht : (total ι B).step N.lo = ⊤ := by
      apply top_unique
      rw [← (total ι B).internal.submodule_iSup_eq_top]
      refine iSup_le fun i ↦ ?_
      by_cases hi : (total ι B).piece i = ⊥
      · exact hi.le.trans bot_le
      exact (total ι B).piece_le_step (bounds hi).1
    rw [ht, Submodule.map_top, e.range]
  · have hb : (total ι B).step (N.hi + 1) = ⊥ := by
      apply bot_unique
      refine iSup₂_le fun i hi ↦ le_of_eq ?_
      by_contra hn
      exact (not_le_of_gt (Int.lt_of_add_one_le hi)) (bounds hn).2
    rw [hb, Submodule.map_bot]
  · rintro p _ ⟨v, hv, rfl⟩ hn ho
    have hm := homogeneous_of_orthogonal e N B hpair p v hv ho
    have hv0 : v ≠ 0 := fun h ↦ hn (by rw [h, map_zero])
    have hx : tensorHodgeCoords B ι v ≠ 0 :=
      fun h ↦ hv0 ((tensorHodgeCoords B ι).map_eq_zero_iff.mp h)
    have hpos : 0 < (inner ℂ (tensorHodgeCoords B ι v) (tensorHodgeCoords B ι v)).re := by
      rw [show (inner ℂ (tensorHodgeCoords B ι v) (tensorHodgeCoords B ι v)).re =
        ‖tensorHodgeCoords B ι v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
      exact pow_pos (norm_pos_iff.mpr hx) _
    rw [hpair p _ _ hm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hpos
    exact hpos

/-- The flag's Hermitian projection agrees, on every tensor, with the total
weight projection. This comparison does not require either endpoint formula. -/
theorem projection (U : Flag N)
    (hf : ∀ p, U.fil p = ((total ι B).step p).map e.toLinearMap)
    (p : ℤ) (v : 𝕋) : U.Q p (e v) = e ((total ι B).proj p v) := by
  obtain ⟨s, x, hx, rfl⟩ := (total ι B).decompose v
  simp only [map_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hg : e (x q) ∈ U.grade q := by
    constructor
    · rw [hf]
      exact Submodule.mem_map_of_mem ((total ι B).piece_le_step le_rfl (hx q hq))
    · intro w hw
      rw [hf] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      change N.h (e y) (e (x q)) = 0
      rw [pair_proj e N B hpair q y _ (hx q hq),
        (total ι B).proj_below (show q < q + 1 by omega) hy, map_zero, map_zero,
        LinearMap.zero_apply]
  rw [Q_on_grade U p hg, (total ι B).proj_piece p q _ (hx q hq)]
  split <;> simp only [map_zero]

end Positive.Active.Deng.TensorFlag43
end
