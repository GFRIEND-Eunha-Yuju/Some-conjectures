import QBase

noncomputable section
namespace ELV

variable {m n k : ℕ}
variable {E F : Type} [NormedAddCommGroup E]
  [NormedAddCommGroup F]

theorem join_dist_inl {p : Fin m → E} {q : Fin n → F} (i j : Fin m) :
    dist (joinPts p q (.inl i)) (joinPts p q (.inl j)) = dist (p i) (p j) := by
  simp [joinPts]

theorem join_dist_inr {p : Fin m → E} {q : Fin n → F} (i j : Fin n) :
    dist (joinPts p q (.inr i)) (joinPts p q (.inr j)) = dist (q i) (q j) := by
  simp [joinPts]

theorem join_dist_cross {p : Fin m → E} {q : Fin n → F} {r : ℝ}
    (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ j, ‖q j‖ = r) (i : Fin m) (j : Fin n) :
    dist (joinPts p q (.inl i)) (joinPts p q (.inr j)) = Real.sqrt (1 + r^2) := by
  simp [joinPts, WithLp.prod_dist_eq_of_L2, hp, hq]

theorem join_injective {p : Fin m → E} {q : Fin n → F} {r : ℝ}
    (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ j, ‖q j‖ = r)
    (ip : Function.Injective p) (iq : Function.Injective q) :
    Function.Injective (joinPts p q) := by
  intro i j he
  have hd := dist_eq_zero.mpr he
  cases i <;> cases j
  · rw [join_dist_inl] at hd
    exact congrArg _ (ip (dist_eq_zero.mp hd))
  · rw [join_dist_cross hp hq] at hd
    exact False.elim ((ne_of_gt (by positivity : 0 < Real.sqrt (1 + r^2))) hd)
  · rw [dist_comm, join_dist_cross hp hq] at hd
    exact False.elim ((ne_of_gt (by positivity : 0 < Real.sqrt (1 + r^2))) hd)
  · rw [join_dist_inr] at hd
    exact congrArg _ (iq (dist_eq_zero.mp hd))

theorem join_top {p : Fin m → E} {q : Fin n → F} {r : ℝ} {D : Finset ℝ}
    (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ j, ‖q j‖ = r)
    (hc : D.card = k) (hpos : ∀ t ∈ D, 0 < t)
    (hD : ∀ t : ℝ, t ∈ D ↔ ∃ i j, i ≠ j ∧ dist (p i) (p j) = t)
    (hm : Real.sqrt (1 + r^2) ∈ D)
    (hs : ∀ i j, ∀ t ∈ D, dist (q i) (q j) < t) :
    IsTop (joinPts p q) D k ∧
    (∀ i j, i ≠ j → (largeGraph (joinPts p q) D).Adj (.inl i) (.inl j)) ∧
    (∀ i j, ¬ (largeGraph (joinPts p q) D).Adj (.inr i) (.inr j)) ∧
    (∀ i j, (largeGraph (joinPts p q) D).Adj (.inl i) (.inr j)) := by
  refine ⟨⟨hc, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, j, _, he⟩ := (hD t).mp ht
    exact ⟨hpos t ht, .inl i, .inl j, (join_dist_inl i j).trans he⟩
  · intro i j h t ht
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases hij : i = j
        · subst j; rw [dist_self]; exact hpos t ht
        · rw [join_dist_inl] at h
          exact False.elim (h ((hD _).mpr ⟨i, j, hij, rfl⟩))
      | inr j =>
        rw [join_dist_cross hp hq] at h
        exact False.elim (h hm)
    | inr i =>
      cases j with
      | inl j =>
        rw [dist_comm, join_dist_cross hp hq] at h
        exact False.elim (h hm)
      | inr j =>
        rw [join_dist_inr]
        exact hs i j t ht
  · intro i j hij
    refine ⟨by simpa using hij, ?_⟩
    rw [join_dist_inl]
    exact (hD _).mpr ⟨i, j, hij, rfl⟩
  · intro i j h
    have hd := h.2
    rw [join_dist_inr] at hd
    exact lt_irrefl _ (hs i j _ hd)
  · intro i j
    refine ⟨by simp, ?_⟩
    rw [join_dist_cross hp hq]
    exact hm

end ELV

