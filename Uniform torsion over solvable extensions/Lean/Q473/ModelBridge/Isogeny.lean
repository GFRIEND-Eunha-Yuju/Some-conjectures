import Q473.Rank.Isogeny

/-! A projection encodes the two factors of a product. The original
isogeny and a quasi-inverse supply some multiplier. The bound concerns
the choice of a new pair, independently of that initial multiplier. -/
namespace Q473.ModelBridge

open Q473.Rank

def BoundedCorners (T : Type) [Ring T] (B : ℕ) : Prop :=
  ∀ e : T, (∃ n : ℕ, CornerMultiplier e n) →
    ∃ n : ℕ, n ≤ B ∧ CornerMultiplier e n

theorem BoundedCorners.transport {R T : Type} [Ring R] [Ring T] {B C : ℕ}
    (h : BoundedCorners R B) (φ : T ≃+* R) (hle : B ≤ C) :
    BoundedCorners T C := by
  rintro e ⟨n, hn⟩
  obtain ⟨k, hk, hmult⟩ := h (φ e) ⟨n, hn.map φ.toRingHom⟩
  have hm : CornerMultiplier (φ.symm (φ e)) k := hmult.map φ.symm.toRingHom
  rw [φ.symm_apply_apply] at hm
  exact ⟨k, hk.trans hle, hm⟩

theorem BoundedCorners.kernel {T : Type} [Ring T] {B g : ℕ}
    (h : BoundedCorners T B) {e : T} (he : ∃ n : ℕ, CornerMultiplier e n)
    (M : Type*) [AddCommGroup M] [Module T M]
    (ht : ∀ n : ℕ, 0 < n →
      {m : M | e • m = m ∧ n • m = 0}.Finite ∧
      {m : M | e • m = m ∧ n • m = 0}.ncard ≤ n ^ (2 * g)) :
    ∃ (n : ℕ) (x y : T), 0 < n ∧ n ≤ B ∧ CornerPair e x y n ∧
      {m : M | e • m = m ∧ x • m = 0}.Finite ∧
      {m : M | e • m = m ∧ x • m = 0}.ncard ≤ B ^ (2 * g) :=
  bounded_corner_kernel (h e he) M ht

end Q473.ModelBridge
