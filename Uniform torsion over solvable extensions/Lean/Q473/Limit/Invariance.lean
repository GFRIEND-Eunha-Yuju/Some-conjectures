import Q473.Limit.RankOne

/-! The invariant line over the extension field yields the invariant
base-field subspace needed for the lattice argument. -/

namespace Q473.Limit

variable {I N k L : Type} [Fintype I] [Fintype N] [Field k] [Field L] [Algebra k L]

/-- Combining the blocks intertwines the diagonal action with scalar extension. -/
theorem combineBlocks_action (β : I → L) (A : N → N → k) (x y : I × N → k)
    (h : ∀ i a, y (i, a) = ∑ b, A a b * x (i, b)) (a : N) :
    combineBlocks β y a = ∑ b, algebraMap k L (A a b) * combineBlocks β x b := by
  change (∑ i, β i * algebraMap k L (y (i, a))) =
    ∑ b, algebraMap k L (A a b) * ∑ i, β i * algebraMap k L (x (i, b))
  simp only [h, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mapsTo_restrictedLine {G : Type*} [Group G] (J : Subgroup G)
    (β : Module.Basis I k L) (v : N → L) (T : Set (I × N → k)) [SMul G ↥T]
    (A : G → N → N → k)
    (hact : ∀ (g : G) (x : ↥T) (i : I) (a : N),
      ((g • x : ↥T) : I × N → k) (i, a) = ∑ b, A g a b * (x : I × N → k) (i, b))
    (hline : ∀ g ∈ J, ∃ c : L, ∀ a,
      (∑ b, algebraMap k L (A g a b) * v b) = c * v a) :
    ∀ g ∈ J, Set.MapsTo (g • ·)
      {x : ↥T | (x : I × N → k) ∈ restrictedLine β v}
      {x : ↥T | (x : I × N → k) ∈ restrictedLine β v} := by
  intro g hg x hx
  obtain ⟨c, hc⟩ := hline g hg
  change combineBlocks β (x : I × N → k) ∈ Submodule.span L ({v} : Set (N → L)) at hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hx
  change combineBlocks β ((g • x : ↥T) : I × N → k) ∈ Submodule.span L ({v} : Set (N → L))
  refine Submodule.mem_span_singleton.mpr ⟨d * c, ?_⟩
  funext a
  rw [combineBlocks_action β (A g) (x : I × N → k)
    ((g • x : ↥T) : I × N → k) (hact g x) a, ← hd]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← hc a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

end Q473.Limit
