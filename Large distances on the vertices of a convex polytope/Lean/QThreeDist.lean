import QThreeGraph
namespace ELV
open Sum

noncomputable def pyramidPts {n : ℕ} (x : Fin 5 → Plane3) (y : Fin n → Plane3)
    (a b : ℝ) : Option (Fin 5 ⊕ Fin n) → Model3
  | none => WithLp.toLp 2 (0,a)
  | some (.inl i) => WithLp.toLp 2 (x i,0)
  | some (.inr i) => WithLp.toLp 2 (y i,b)

theorem pyramid_injective {n : ℕ} (x : Fin 5 → Plane3) (y : Fin n → Plane3)
    (a b : ℝ) (ha : 0 < a) (hb : b < 0)
    (ix : Function.Injective x) (iy : Function.Injective y) :
    Function.Injective (pyramidPts x y a b) := by
  intro i j h
  have h₁ := congrArg (fun z : Model3 => z.fst) h
  have h₂ := congrArg (fun z : Model3 => z.snd) h
  rcases i with _ | (i|i) <;> rcases j with _ | (j|j) <;>
    simp [pyramidPts, ha.ne, ha.ne', hb.ne, hb.ne', (hb.trans ha).ne,
      (hb.trans ha).ne', ix.eq_iff, iy.eq_iff] at h₁ h₂ ⊢ <;> assumption

set_option maxHeartbeats 800000 in
theorem pyramid_distances {n : ℕ} (x : Fin 5 → Plane3) (y : Fin n → Plane3)
    (a b s t : ℝ) (hs : 0 < s) (hst : s < t)
    (es : s ^ 2 = (5 - Real.sqrt 5) / 2) (et : t ^ 2 = (5 + Real.sqrt 5) / 2)
    (ea : s ^ 2 = 1 + a ^ 2) (eb : s ^ 2 = (1/100:ℝ)^2 + (a-b)^2)
    (ec : (1+1/100:ℝ)^2 + b^2 < s^2) (hs1 : 1 < s)
    (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1/100)
    (hd : ∀ i j, i ≠ j → dist (x i) (x j) ^ 2 = (5 - Real.sqrt 5) / 2 ∨
      dist (x i) (x j) ^ 2 = (5 + Real.sqrt 5) / 2)
    (ht : ∃ i j, dist (x i) (x j) ^ 2 = (5 + Real.sqrt 5) / 2) :
    let p := pyramidPts x y a b
    IsTop p {s,t} 2 ∧
    (∀ i j, i ≠ j → (largeGraph p {s,t}).Adj (some (.inl i)) (some (.inl j))) ∧
    (∀ i j, ¬ (largeGraph p {s,t}).Adj (some (.inr i)) (some (.inr j))) ∧
    (∀ i j, ¬ (largeGraph p {s,t}).Adj (some (.inl i)) (some (.inr j))) ∧
    (∀ i, (largeGraph p {s,t}).Adj none (some i)) := by
  dsimp only
  apply pyramid_graph _ s t hs hst
  · rintro (i|i) <;> apply (sq_eq_sq₀ dist_nonneg hs.le).mp <;>
      simp [pyramidPts, pythag3, hx, hy, ea.symm]
    simpa using eb.symm
  · intro i j hij
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hd i j hij with h|h
    · left; apply (sq_eq_sq₀ dist_nonneg hs.le).mp
      simp [pyramidPts, h, es]
    · right; apply (sq_eq_sq₀ dist_nonneg (hs.trans hst).le).mp
      simp [pyramidPts, h, et]
  · obtain ⟨i,j,h⟩ := ht
    refine ⟨i,j,(sq_eq_sq₀ dist_nonneg (hs.trans hst).le).mp ?_⟩
    simp [pyramidPts, h, et]
  · intro i j
    apply (sq_lt_sq₀ dist_nonneg hs.le).mp
    have h := dist_le_norm_add_norm (y i) (y j)
    rw [hy,hy] at h
    simp only [pyramidPts, pythag3, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans_lt
      ((sq_lt_sq₀ (by norm_num) hs.le).mpr (by linarith))
  · intro i j
    apply (sq_lt_sq₀ dist_nonneg hs.le).mp
    have h := dist_le_norm_add_norm (x i) (y j)
    rw [hx,hy] at h
    simp only [pyramidPts, pythag3, zero_sub, neg_sq]
    exact lt_of_le_of_lt (add_le_add_left (pow_le_pow_left₀ dist_nonneg h 2) _) ec

end ELV

