import Mathlib

/-!
Equations of one affine piece of a projective fibre. The input consists of
the source equations, a chosen source and target chart, and one local formula
for the map with its open condition. The outer chart cover and finiteness
of the quotient algebra are separate geometric inputs.
-/

namespace Q472.Abelian.Equations

variable {R L : Type*} [CommRing R] [Field L] {d s : ℕ}

private def block {m n : ℕ} (f : Fin m → R) (g : Fin n → R)
    (k : Fin (m + n)) : R :=
  if h : k.val < m then f ⟨k.val, h⟩ else g ⟨k.val - m, by omega⟩

private theorem block_iff {m n : ℕ} (f : Fin m → R) (g : Fin n → R)
    (p : R → Prop) :
    (∀ k, p (block f g k)) ↔ (∀ k, p (f k)) ∧ ∀ k, p (g k) := by
  constructor
  · intro h
    constructor
    · intro k
      have h₁ := h ⟨k.val, by omega⟩
      rw [block, dif_pos k.isLt] at h₁
      exact h₁
    · intro k
      have h₂ := h ⟨m + k.val, by omega⟩
      rw [block, dif_neg (show ¬ m + k.val < m by omega)] at h₂
      have he : (⟨m + k.val - m, by omega⟩ : Fin n) = k := by
        apply Fin.ext
        change m + k.val - m = k.val
        omega
      rw [he] at h₂
      exact h₂
  · rintro ⟨hf, hg⟩ k
    unfold block
    split
    · exact hf _
    · exact hg _

private theorem pair_iff (u v : R) (p : R → Prop) :
    (∀ k : Fin 2, p (![u, v] k)) ↔ p u ∧ p v := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨hu, hv⟩ k
    fin_cases k
    · exact hu
    · exact hv

private theorem inverse_iff (z u v : L) :
    z * (u * v) = 1 ↔ u ≠ 0 ∧ v ≠ 0 ∧ z = (u * v)⁻¹ := by
  constructor
  · intro h
    have h₁ : u ≠ 0 := by
      intro hu
      simp [hu] at h
    have h₂ : v ≠ 0 := by
      intro hv
      simp [hv] at h
    refine ⟨h₁, h₂, ?_⟩
    apply mul_right_cancel₀ (mul_ne_zero h₁ h₂)
    rw [h, inv_mul_cancel₀ (mul_ne_zero h₁ h₂)]
  · rintro ⟨hu, hv, rfl⟩
    exact inv_mul_cancel₀ (mul_ne_zero hu hv)

variable (F : Fin s → R) (X : Fin d → R) (z : R) (i j : Fin d)
  (Y : Fin d → R) (b : R × (Fin d → R))

/-- The inverse variable enforces both open conditions at once. -/
def system : Fin (s + (2 + d)) → R :=
  block F (block ![X i - 1, z * (b.1 * b.2 j) - 1]
    (fun a => b.2 a * Y j - b.2 j * Y a))

variable (ev : R →+* L)

theorem system_zero_iff' :
    (∀ a, ev (system F X z i j Y b a) = 0) ↔
      (∀ a, ev (F a) = 0) ∧ ev (X i) = 1 ∧ ev b.1 ≠ 0 ∧
      ev (b.2 j) ≠ 0 ∧ ev z = (ev b.1 * ev (b.2 j))⁻¹ ∧
      ∀ a, ev (b.2 a) * ev (Y j) = ev (b.2 j) * ev (Y a) := by
  unfold system
  rw [block_iff _ _ (fun u => ev u = 0), block_iff _ _ (fun u => ev u = 0),
    pair_iff _ _ (fun u => ev u = 0)]
  simp only [map_sub, map_mul, map_one, sub_eq_zero, inverse_iff, and_assoc]

theorem system_zero_iff (_hY : ev (Y j) ≠ 0) :
    (∀ a, ev (system F X z i j Y b a) = 0) ↔
      (∀ a, ev (F a) = 0) ∧ ev (X i) = 1 ∧ ev b.1 ≠ 0 ∧
      ev (b.2 j) ≠ 0 ∧ ev z = (ev b.1 * ev (b.2 j))⁻¹ ∧
      ∀ a, ev (b.2 a) * ev (Y j) = ev (b.2 j) * ev (Y a) :=
  system_zero_iff' F X z i j Y b ev

theorem projective_iff (hY : ev (Y j) ≠ 0) :
    (ev (b.2 j) ≠ 0 ∧ ∀ a, ev (b.2 a) * ev (Y j) = ev (b.2 j) * ev (Y a)) ↔
      ∃ c : L, c ≠ 0 ∧ ∀ a, ev (b.2 a) = c * ev (Y a) := by
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨ev (b.2 j) / ev (Y j), div_ne_zero hb hY, ?_⟩
    intro a
    rw [div_mul_eq_mul_div, eq_div_iff hY]
    exact h a
  · rintro ⟨c, hc, h⟩
    constructor
    · rw [h j]
      exact mul_ne_zero hc hY
    · intro a
      rw [h a, h j]
      ring

end Q472.Abelian.Equations
