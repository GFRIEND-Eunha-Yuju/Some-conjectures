import Bridge
import Balance
import Euler
namespace Israel
theorem graph_inv {G : Type} [AddCommGroup G] (n : ℕ) (hn : 1 < n) (F : ℕ → G)
    (h0 : F 0 = 0) (hd : ∀ x a : ℕ, a < 10 → F (10*x+a)=F x+F a)
    (y : ℕ) : ∃ z : ℕ, F (n*z) - F z = -(F (n*y) - F y) := by
  have bal : ∀ f : Fin n → ℤ, ∑ e, f (src407 n e) = ∑ e, f (dst407 n hn e) := by
    intro f
    have h := flow_sum n (fun i => f ⟨i%n,Nat.mod_lt _ (by omega)⟩)
    rw [Finset.sum_sub_distrib,sub_eq_zero] at h
    refine Eq.trans ?_ (h.trans ?_) <;> apply Finset.sum_congr rfl <;> intro e _ <;> apply congrArg f <;> apply Fin.ext
    · exact (Nat.mod_eq_of_lt (src407 n e).isLt).symm
    · exact Nat.mod_mod _ _
  have inv := euler_inverse (src407 n) (dst407 n hn) (fun e => F (e.val%10)-F (e.val/n))
    ⟨0, by omega⟩ (reach407 n F)
    (fun v b => ⟨b, by simp⟩) (forward407 n hn F hd)
    (by
      intro x y z a b H K i
      obtain ⟨j,hj⟩ := H i
      obtain ⟨k,hk⟩ := K j
      exact ⟨k, by rw [hk,hj,add_assoc]⟩)
    (conn407 n hn) bal (labels_sum n F)
  obtain ⟨z,hz⟩ := reverse407 n hn F hd inv (n*y) y 0 (by omega) (by simp) 0
  exact ⟨z,by simpa [h0] using hz⟩
end Israel
