import Base
open Filter Topology
namespace EES
variable {V : Type} [Fintype V]
theorem strictFit (G : SimpleGraph V) (d : ℝ) (x : V → ℝ)
    (h : ∀ u v, G.Adj u v → 1 < |x u - x v| ∧ |x u - x v| < d) : Fits G d := by
  classical
  let f : V → ℝ := fun v => ((Fintype.equivFin V v).val : ℝ)
  have hf : Function.Injective f := by
    intro a b e
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    dsimp [f] at e
    exact_mod_cast e
  let y : ℝ → V → ℝ := fun t v => x v + t * f v
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u v, y t u = y t v → u = v := by
    apply eventually_all.mpr
    intro u
    apply eventually_all.mpr
    intro v
    by_cases huv : u = v
    · exact Eventually.of_forall fun _ _ => huv
    have hn : f u - f v ≠ 0 := sub_ne_zero.mpr (hf.ne huv)
    let c := (x v - x u) / (f u - f v)
    have hc : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≠ c := by
      by_cases hz : c = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hz]
        exact ne_of_gt (show 0 < t from ht)
      · exact (eventually_ne_nhds (Ne.symm hz)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hc] with t ht he
    apply False.elim
    apply ht
    apply (eq_div_iff hn).mpr
    dsimp [y] at he
    linarith
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u v, G.Adj u v →
      1 ≤ |y t u - y t v| ∧ |y t u - y t v| ≤ d := by
    apply eventually_all.mpr
    intro u
    apply eventually_all.mpr
    intro v
    by_cases huv : G.Adj u v
    · have hc : Continuous (fun t => |y t u - y t v|) := by unfold y; fun_prop
      have ht : Tendsto (fun t => |y t u - y t v|) (𝓝[>] (0:ℝ)) (𝓝 |x u - x v|) := by
        simpa [y] using (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
      filter_upwards [ht.eventually (Ioo_mem_nhds (h u v huv).1 (h u v huv).2)] with t ht'
      exact fun _ => ⟨ht'.1.le, ht'.2.le⟩
    · exact Eventually.of_forall fun _ e => (huv e).elim
  obtain ⟨t, hi', hb'⟩ := (hi.and hb).exists
  exact ⟨y t, fun {u v} => hi' u v, hb'⟩

theorem perturb (G : SimpleGraph V) (d : ℝ) (x : V → ℝ)
    (h : ∀ u v, G.Adj u v → 1 ≤ |x u - x v| ∧ |x u - x v| ≤ d)
    (δ : ℝ) (hδ : d < δ) : Fits G δ := by
  by_cases hd : 0 < d
  · obtain ⟨c,hc,hc'⟩ := exists_between (show 1 < δ / d from (one_lt_div hd).mpr hδ)
    apply strictFit G δ (fun v => c * x v)
    intro u v e
    rw [← mul_sub, abs_mul, abs_of_pos (show 0 < c by linarith)]
    obtain ⟨a,b⟩ := h u v e
    exact ⟨by nlinarith, lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by linarith)) ((lt_div_iff₀ hd).mp hc')⟩
  · apply strictFit G δ x
    intro u v e
    obtain ⟨a,b⟩ := h u v e
    exfalso
    linarith
end EES

