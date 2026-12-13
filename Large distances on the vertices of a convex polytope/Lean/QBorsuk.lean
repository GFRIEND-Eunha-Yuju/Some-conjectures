import Mathlib

/- Compactness of a single ball supplies the common finite bound, avoiding
   explicit grid enumeration in each dimension. -/
namespace Q410

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def BorsukBound (n : ℕ) : Prop :=
  ∀ S : Set E, IsCompact S → Metric.diam S = 1 →
    ∃ c : E → Fin n, ∀ i, Metric.diam {x | x ∈ S ∧ c x = i} < 1

noncomputable def borsuk : ℕ := sInf {n | BorsukBound E n}

theorem borsuk_spec [FiniteDimensional ℝ E] : BorsukBound E (borsuk E) := by
  classical
  have hex : {n | BorsukBound E n}.Nonempty := by
    have hc : Metric.closedBall (0 : E) 1 ⊆ ⋃ y : E, Metric.ball y (1/3) := by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball.mpr (by simp)⟩
    obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : E) 1).elim_finite_subcover
      (fun y => Metric.ball y (1/3)) (fun _ => Metric.isOpen_ball) hc
    have cover : ∀ z ∈ Metric.closedBall (0 : E) 1, ∃ y : ↥s, dist z (y : E) < 1/3 := by
      intro z hz
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hz)
      obtain ⟨hys, hb⟩ := Set.mem_iUnion.mp hy
      exact ⟨⟨y, hys⟩, Metric.mem_ball.mp hb⟩
    obtain ⟨y₀, _⟩ := cover 0 (Metric.mem_closedBall.mpr (by simp))
    refine ⟨Fintype.card ↥s, ?_⟩
    intro S hS hd
    have hne : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h] at hd
      simp at hd
    obtain ⟨a, ha⟩ := hne
    have aux : ∀ x : E, ∃ y : ↥s, x ∈ S → dist (x-a) (y : E) < 1/3 := by
      intro x
      by_cases hx : x ∈ S
      · have hx' : x-a ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, ← hd]
          exact Metric.dist_le_diam_of_mem hS.isBounded hx ha
        obtain ⟨y, hy⟩ := cover (x-a) hx'
        exact ⟨y, fun _ => hy⟩
      · exact ⟨y₀, fun h => (hx h).elim⟩
    choose c hc' using aux
    refine ⟨fun x => Fintype.equivFin ↥s (c x), fun i => lt_of_le_of_lt ?_ (show (2:ℝ)/3 < 1 by norm_num)⟩
    apply Metric.diam_le_of_forall_dist_le (by norm_num)
    rintro x ⟨hx, hxi⟩ y ⟨hy, hyi⟩
    have he : c x = c y := (Fintype.equivFin ↥s).injective (hxi.trans hyi.symm)
    have hh := hc' y hy
    rw [← he, dist_comm] at hh
    have ht := dist_triangle (x-a) (c x : E) (y-a)
    rw [dist_sub_right] at ht
    linarith [hc' x hx]
  exact Nat.sInf_mem hex

theorem borsuk_le {n : ℕ} (h : BorsukBound E n) : borsuk E ≤ n :=
  Nat.sInf_le (s := {m | BorsukBound E m}) h

end Q410
