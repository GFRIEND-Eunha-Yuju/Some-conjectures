import JointExpand
import JointTriple
open Finset Filter
namespace Smith.Decay
def B (a : I → ZMod 14) (c : I → ℕ) (k : ℕ) (M : ℝ) : Prop :=
  ∀ p : I → ℕ, (∀ i, p i < c i) → ∀ z : ℂ, ‖z‖ = 1 → ‖T a c p z k‖ ≤ (10:ℝ)^k*M

theorem base (a : I → ZMod 14) (c : I → ℕ) (k : ℕ) : B a c k 1 := by
  intro p hp z hz
  apply le_trans (norm_sum_le _ _)
  simp [hz]

theorem step (a : I → ZMod 14) (c : I → ℕ) (r L b : ℕ) (hb : 1 < b)
    (hr : ∀ i, c i < 10^r) (hl : ∀ i, c i*(b*10^r)+c i < 10^L) (hL : b*10^r < 10^L)
    (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1)
    (gap : ∀ z : ℂ, ‖z‖ = 1 → ‖1 + ph a c*z + ph a (fun i => c i*b)*z^b‖ ≤ 3-δ)
    (k : ℕ) (M : ℝ) (hM : 0 < M) (h : B a c k M) :
    B a c (L+k) ((1 - δ/(10:ℝ)^L)*M) := by
  intro p hp z hz
  have hz' : ‖z^(10^L)‖ = 1 := by simp [hz]
  let f := fun x : ℕ => ph a (fun i => (c i*x+p i)%10^L) * z^x *
       T a c (fun i => (c i*x+p i)/10^L) (z^(10^L)) k
  have hf (x : ℕ) (hx : x < 10^L) : ‖f x‖ ≤ 10^k*M := by
    simp only [f, norm_mul, ph_norm, norm_pow, hz, one_pow, one_mul]
    apply h _ _ _ hz'
    intro i
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    calc
      _ < c i*x+c i := Nat.add_lt_add_left (hp i) _
      _ = c i*(x+1) := by ring
      _ ≤ c i*10^L := Nat.mul_le_mul_left _ hx
  let t := T a c (fun _ => 0) (z^(10^L)) k
  have hh (j : ℕ) (hj : j ≤ b) :
      f (j*10^r) = (ph a (fun i => c i*j) * (z^(10^r))^j) * (ph a p * t) := by
    have hab (i : I) : c i*(j*10^r)+p i < 10^L := by
      exact lt_trans (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)) (hp i)) (hl i)
    have he : (fun i => (c i*(j*10^r)+p i)%10^L) = fun i => c i*j*10^r+p i := by
      funext i
      rw [Nat.mod_eq_of_lt (hab i), mul_assoc]
    have he' : (fun i => (c i*(j*10^r)+p i)/10^L) = fun _ => 0 := by
      exact funext fun i => Nat.div_eq_of_lt (hab i)
    unfold f
    rw [he, he', ph_add a _ p r (fun i => lt_trans (hp i) (hr i)), mul_comm j, pow_mul]
    unfold t
    ring
  have h0 := hh 0 (by omega)
  have h1 := hh 1 (by omega)
  have pu : ph a (fun _ => 0) = 1 := by simp [ph]
  simp [pu] at h0
  simp at h1
  have ht : ‖f 0 + f (10^r) + f (b*10^r)‖ ≤ (3-δ)*(10^k*M) := by
    have ht' := h (fun _ => 0) (fun i => Nat.zero_lt_of_lt (hp i)) _ hz'
    rw [h0,h1,hh b le_rfl]
    have he : ph a p * t + ph a c * z^(10^r) * (ph a p * t) +
      ph a (fun i => c i*b) * (z^(10^r))^b * (ph a p * t) =
      (1 + ph a c * z^(10^r) + ph a (fun i => c i*b) * (z^(10^r))^b) * (ph a p * t) := by ring
    rw [he,norm_mul,norm_mul,ph_norm,one_mul]
    exact mul_le_mul (gap _ (by simp [hz])) ht' (norm_nonneg _) (by linarith)
  rw [expand]
  apply le_trans (joint_triple _ (10^r) (b*10^r) (by positivity)
      (by simpa using Nat.mul_lt_mul_of_pos_right hb (show 0 < 10^r by positivity))
      hL f _ δ hf ht)
  push_cast
  rw [pow_add]
  exact le_of_eq (by field_simp)
end Smith.Decay


