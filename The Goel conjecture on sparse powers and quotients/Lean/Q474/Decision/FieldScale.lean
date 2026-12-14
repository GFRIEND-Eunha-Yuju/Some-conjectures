import Q474.Decision.TracePacking
import Q474.EffectiveGap

open OAI.NumberTheory.Transcendence.Arith
namespace Q474.Decision.FieldCode
variable {K : Type*} [Field K] [NumberField K]

def fieldScale (rel : List Rational.Code) : ℕ :=
  8 * rel.length * packingSize rel.length (Rational.rootBound rel) 2 1

theorem fieldScale_primrec : Primrec fieldScale := by
  have hp := packingSize_primrec.comp (Primrec.list_length.pair
    (Rational.rootBound_primrec.pair ((Primrec.const 2).pair (Primrec.const 1))))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.list_length) hp

theorem small_height_integral (x : K)
    (h : ((minpoly ℚ x).natDegree : ℝ) * height x < 1 / 2) :
    IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (2 : ℝ) := by
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he := Real.exp_lt_exp.mpr (h.trans_le hl)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
  obtain ⟨d,hd,hb,hi⟩ := exists_nat_denom_single x
  have hd' : d < 2 := by exact_mod_cast hb.trans_lt he
  have : d = 1 := by omega
  exact ⟨by simpa [this] using hi, fun σ => (norm_map_le σ x).trans he.le⟩

set_option maxHeartbeats 900000 in
theorem fieldScale_correct {a : K} {rel : List Rational.Code}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (u : K) (hu : Function.Injective (fun n : ℕ => u ^ n)) :
    4 ≤ (fieldScale rel : ℝ) * height u := by
  let M := packingSize rel.length (Rational.rootBound rel) 2 1
  have hn : Module.finrank ℚ K = rel.length := by
    rw [Module.finrank_eq_card_basis (generatorBasis a hgen), Fintype.card_fin,hr.1]
  by_contra! h
  change (((8 * rel.length * M : ℕ) : ℝ) * height u) < 4 at h
  push_cast at h
  have ht (i : Fin (M+1)) : IsIntegral ℤ (u ^ i.val) ∧
      ∀ σ : K →+* ℂ, ‖σ (u ^ i.val)‖ ≤ (2 : ℝ) := by
    apply small_height_integral
    have hd := jointDegree_le (fun _ : Unit => u ^ i.val)
    rw [jointDegree_const, hn] at hd
    rw [height_pow, ← mul_assoc]
    have hle : ((minpoly ℚ (u ^ i.val)).natDegree : ℝ) * i.val ≤ (rel.length : ℝ) * M :=
      by exact_mod_cast Nat.mul_le_mul hd (Nat.le_of_lt_succ i.isLt)
    linarith only [h, mul_le_mul_of_nonneg_right hle (height_nonneg u)]
  have hb := packing_bound a hgen (Rational.rootBound rel) 2 1 (Nat.succ_pos _)
    (by decide) (by decide) ha (Rational.root_norm hr) (fun i : Fin (M+1) => u ^ i.val)
    (hu.comp Fin.val_injective) (fun i => by simpa using (ht i).1)
    (fun i => by simpa using (ht i).2)
  rw [Fintype.card_fin, ← hr.1] at hb
  exact Nat.not_succ_le_self M hb

end Q474.Decision.FieldCode
