import UpperBulkBase
import DegreeBase

namespace Q404
open Finset
noncomputable section
namespace BulkCount
variable {N : ℕ}

def left (i : Fin (bulk N)) : Fin N := ⟨2 * (reserve N + i.val), by
  have h := i.isLt
  unfold bulk at h
  omega⟩

def right (i : Fin (bulk N)) : Fin N := ⟨2 * (reserve N + i.val) + 1, by
  have h := i.isLt
  unfold bulk at h
  omega⟩

lemma decompose (f : Fin N → ℝ) (b : ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ b) :
    let t := (∑ i : Fin (bulk N), f (left i)) + ∑ i : Fin (bulk N), f (right i)
    t ≤ ∑ i, f i ∧ (∑ i, f i) ≤ t + ((N:ℝ) - 2 * bulk N) * b := by
  let S := univ.image (@left N)
  let T := univ.image (@right N)
  have hu : Function.Injective (@left N) := by
    intro i j eq
    have hh := congrArg Fin.val eq
    simp only [left] at hh
    omega
  have hv : Function.Injective (@right N) := by
    intro i j eq
    have hh := congrArg Fin.val eq
    simp only [right] at hh
    omega
  have hst : Disjoint S T := by
    apply disjoint_left.mpr
    intro k hk htk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    obtain ⟨j,_,he⟩ := mem_image.mp htk
    have hh := congrArg Fin.val he
    simp only [left,right] at hh
    omega
  have eq : (∑ i ∈ S ∪ T, f i) = (∑ i : Fin (bulk N), f (left i)) +
      ∑ i : Fin (bulk N), f (right i) := by
    rw [sum_union hst, sum_image hu.injOn, sum_image hv.injOn]
  have hc : ((S ∪ T)ᶜ.card : ℝ) = (N:ℝ) - 2 * bulk N := by
    have hh := card_le_univ (S ∪ T)
    rw [card_compl, Nat.cast_sub hh, card_union_of_disjoint hst,
        card_image_of_injective _ hu, card_image_of_injective _ hv]
    simp [two_mul]
  have hlow : 0 ≤ ∑ i ∈ (S ∪ T)ᶜ, f i := sum_nonneg fun i _ => (hf i).1
  have hhigh : (∑ i ∈ (S ∪ T)ᶜ, f i) ≤ ((N:ℝ) - 2 * bulk N) * b := by
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => (hf i).2
  dsimp only
  rw [←eq, ←sum_add_sum_compl (S ∪ T) f]
  exact ⟨le_add_of_nonneg_right hlow, add_le_add_right hhigh _⟩

def w (i j : Fin N) : ℝ := if Nat.Prime (i.val + j.val + 2) then 1 else 0
lemma row (i : Fin N) : (Guy.deg i : ℝ) = ∑ j, w i j := by simp [Guy.deg, w]

lemma even (i j : Fin N) (he : 2 ∣ i.val + j.val + 2) (hj : j.val ≠ 0) : w i j = 0 := by
  unfold w
  split_ifs with h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp he
    omega
  · rfl

lemma same [NeZero (bulk N)] (i : Fin N) (p : Fin (bulk N) → Fin N)
    (hp : ∀ j, 2 ∣ i.val + (p j).val + 2) (hz : ∀ j, (p j).val = 0 → j = 0) :
    ∑ j, w i (p j) ≤ 1 := by
  calc
    _ ≤ ∑ j : Fin (bulk N), if j = 0 then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro j _
      split_ifs with h
      · unfold w; split <;> norm_num
      · exact (even i (p j) (hp j) (mt (hz j) h)).le
    _ = 1 := by simp

lemma cross (i j : Fin (bulk N)) :
    w (left i) (right j) = adj N i j ∧ w (right i) (left j) = adj N i j := by
  unfold w left right adj
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  ring_nf
  simp

def weight (N : ℕ) (i : Fin (bulk N)) := ∑ j, (adj N i j : ℝ)

lemma pair [NeZero (bulk N)] (i : Fin (bulk N)) :
    2 * weight N i ≤ (Guy.deg (left i) : ℝ) + Guy.deg (right i) ∧
    (Guy.deg (left i) : ℝ) + Guy.deg (right i) ≤
      2 * weight N i + 2 * ((N:ℝ) - 2 * bulk N + 1) := by
  have bw : ∀ a b : Fin N, 0 ≤ w a b ∧ w a b ≤ 1 := by
    intros; unfold w; split <;> norm_num
  have hl := decompose _ _ (bw (left i))
  have hr := decompose _ _ (bw (right i))
  have sl := same (left i) (@left N) (by intro j; simp only [left]; omega)
    (by intro j hj; simp only [left] at hj; exact Fin.ext (show j.val = 0 from by omega))
  have sr := same (right i) (@right N) (by intro j; simp only [right]; omega)
    (by intro j hj; simp only [right] at hj; omega)
  have nl : 0 ≤ ∑ j, w (left i) (left j) := sum_nonneg fun j _ => (bw _ _).1
  have nr : 0 ≤ ∑ j, w (right i) (right j) := sum_nonneg fun j _ => (bw _ _).1
  have e1 : (∑ j, w (left i) (right j)) = weight N i := sum_congr rfl fun j _ => (cross i j).1
  have e2 : (∑ j, w (right i) (left j)) = weight N i := sum_congr rfl fun j _ => (cross i j).2
  rw [row, row]
  dsimp only at hl hr
  rw [e1] at hl
  rw [e2] at hr
  constructor <;> linarith

end BulkCount
open BulkCount

lemma avg_diff (N : ℕ) (h : 0 < bulk N) :
    |avg N - Guy.D N| ≤ 20*((reserve N:ℝ)+1) := by
  let : NeZero (bulk N) := ⟨h.ne'⟩
  have hb : 0 < N := by unfold bulk at h; omega
  have hf : 0 < (N:ℝ) := by exact_mod_cast hb
  have hm : 0 < (bulk N : ℝ) := by exact_mod_cast h
  have hsmall : 2 * (bulk N : ℝ) ≤ N := by
    exact_mod_cast (show 2 * bulk N ≤ N by unfold bulk; omega)
  have hbig : (N:ℝ) ≤ 2 * bulk N + 2 * reserve N + 1 := by
    exact_mod_cast (show N ≤ 2 * bulk N + 2 * reserve N + 1 by unfold bulk; omega)
  have ha : 0 ≤ avg N := by unfold avg; positivity
  have hh : avg N ≤ N := by
    unfold avg
    apply (div_le_iff₀ hm).2
    calc
      _ ≤ ∑ _ : Fin (bulk N), ∑ _ : Fin (bulk N), (1:ℝ) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        unfold adj; split <;> norm_num
      _ = (bulk N:ℝ) * bulk N := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hm.le
  have ed : ∑ i : Fin N, (Guy.deg i:ℝ) = Guy.D N * N :=
    (div_mul_cancel₀ _ hf.ne').symm
  have ew : ∑ i, weight N i = avg N * bulk N :=
    (div_mul_cancel₀ _ hm.ne').symm
  have bd := decompose (fun i : Fin N => (Guy.deg i:ℝ)) N (by
    intro i
    constructor
    · positivity
    · exact_mod_cast (show Guy.deg i ≤ N by
        unfold Guy.deg
        simpa using card_le_univ (univ.filter (fun j : Fin N => Nat.Prime (i.val+j.val+2)))))
  dsimp only at bd
  rw [←sum_add_distrib,ed] at bd
  have lo := sum_le_sum (s:=univ) (fun i _ => (pair (N:=N) i).1)
  have hi := sum_le_sum (s:=univ) (fun i _ => (pair (N:=N) i).2)
  rw [←mul_sum, ew] at lo
  rw [sum_add_distrib, sum_add_distrib, ←sum_add_distrib (f:=fun i => (Guy.deg (left i):ℝ)),←mul_sum, ew,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  have hlo := lo.trans bd.1
  have hhi := bd.2.trans (add_le_add_left hi _)
  apply le_of_mul_le_mul_right _ hf
  rw [←abs_of_pos hf,←abs_mul,abs_of_pos hf]
  apply abs_le.mpr
  have h0 := mul_le_mul_of_nonneg_right hsmall ha
  have h4 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (reserve N)) hf.le
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hbig hf.le
    have h2 := mul_le_mul_of_nonneg_right hsmall
      (show 0 ≤ (N:ℝ) - 2 * bulk N + 1 by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hbig hf.le
    have h2 := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ (N:ℝ) - 2 * bulk N by linarith)

    linarith

end
end Q404


