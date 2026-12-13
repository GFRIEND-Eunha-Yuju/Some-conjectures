import Digits
open Finset Filter
namespace Smith.Decay
abbrev I := Fin 14
noncomputable def ph (a : I → ZMod 14) (w : I → ℕ) : ℂ :=
  ZMod.stdAddChar (∑ i, a i * (S (w i) : ZMod 14))
@[simp] theorem ph_norm (a : I → ZMod 14) (w : I → ℕ) : ‖ph a w‖ = 1 := by
  simp [ph]
theorem ph_add (a : I → ZMod 14) (w v : I → ℕ) (k : ℕ) (h : ∀ i, v i < 10^k) :
    ph a (fun i => w i*10^k+v i) = ph a w * ph a v := by
  simp only [ph, S_append (h _), Nat.cast_add, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]
noncomputable def T (a : I → ZMod 14) (c p : I → ℕ) (z : ℂ) (k : ℕ) :=
  ∑ x ∈ range (10^k), ph a (fun i => c i*x+p i) * z^x

theorem sum_blocks (m n : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range (m*n), f i = ∑ y ∈ range m, ∑ x ∈ range n, f (y*n+x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem expand (a : I → ZMod 14) (c p : I → ℕ) (z : ℂ) (L k : ℕ) :
    T a c p z (L+k) = ∑ x ∈ range (10^L),
       ph a (fun i => (c i*x+p i)%10^L) * z^x *
       T a c (fun i => (c i*x+p i)/10^L) (z^(10^L)) k := by
  unfold T
  rw [pow_add, mul_comm (10^L : ℕ), sum_blocks, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e : (fun i => c i*(y*10^L+x)+p i) =
      fun i => (c i*y + (c i*x+p i)/10^L)*10^L + (c i*x+p i)%10^L := by
    funext i
    rw [add_mul, add_assoc, mul_comm (_ / _), Nat.div_add_mod]
    ring
  rw [e, ph_add a _ _ L (fun i => Nat.mod_lt _ (by positivity)), pow_add, mul_comm y, pow_mul]
  ring
end Smith.Decay
