import Perturb
namespace EES
open Filter Topology
variable {V : Type} [Fintype V]

private theorem strictStep (x y a b : ℝ) (h : a ≤ x - y) (hr : x - y = a → 0 < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a < x - y + t*b := by
  rcases h.eq_or_lt with e | e
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact e.trans_lt (lt_add_of_pos_right _ (mul_pos (show 0 < t from ht) (hr e.symm)))
  have hc : Continuous (fun t : ℝ => x - y + t*b) := by fun_prop
  exact (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    (Ioi_mem_nhds (by simpa using e))

theorem smoothFit (G : SimpleGraph V) (d : ℝ) (hd : 1 < d) (hf : Fails G d)
    (x : V → ℝ) (he : ∀ u v, G.Adj u v → 1 ≤ |x u - x v| ∧ |x u - x v| ≤ d)
    (r : V → ℕ) (hr : ∀ u v, G.Adj u v → x v - x u = 1 ∨ x v - x u = -d → r u < r v) : False := by
  let f := fun (t : ℝ) (u : V) => x u + t * (r u : ℝ)
  have pos (u v : V) (g : G.Adj u v) (hu : x v ≤ x u) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < |f t u - f t v| ∧ |f t u - f t v| < d := by
    have e := he u v g
    rw [abs_of_nonneg (sub_nonneg.mpr hu)] at e
    have lo := strictStep (x u) (x v) 1 ((r u : ℝ) - r v) e.1 (fun eq =>
      sub_pos.mpr (Nat.cast_lt.mpr (hr v u g.symm (.inl eq))))
    have hi := strictStep (x v) (x u) (-d) ((r v : ℝ) - r u) (by linarith [e.2]) (fun eq =>
      sub_pos.mpr (Nat.cast_lt.mpr (hr u v g (.inr eq))))
    filter_upwards [lo,hi] with t h k
    dsimp [f]
    rw [abs_of_pos (by linarith : 0 < x u + t * (r u : ℝ) - (x v + t * (r v : ℝ)))]
    constructor <;> linarith
  have all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u v, G.Adj u v →
      1 < |f t u - f t v| ∧ |f t u - f t v| < d := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases g : G.Adj u v
    · rcases le_total (x v) (x u) with h | h
      · exact (pos u v g h).mono fun _ ht _ => ht
      · filter_upwards [pos v u g.symm h] with t ht _
        rwa [abs_sub_comm]
    exact Eventually.of_forall fun _ gg => (g gg).elim
  obtain ⟨t,ht⟩ := all.exists
  exact hf.2 (strictFit G d (f t) ht)
end EES


