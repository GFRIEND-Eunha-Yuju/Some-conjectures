import Mathlib
import Q473.Global

/-! Torsion in a fixed field, with the group acting on geometric points. -/
namespace Q473.Main

variable {G A : Type*} [Group G] [AddCommGroup A]

def division (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {x | n • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change n • x = 0 at hx
    change n • y = 0 at hy
    change n • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change n • x = 0 at hx
    change n • (-x) = 0
    rw [smul_neg, hx, neg_zero]

variable (ρ : G → (A ≃+ A))

/-- Points of finite order fixed by a subgroup of the absolute Galois group. -/
def fixedTorsion (H : Subgroup G) : AddSubgroup A where
  carrier := {x | (∀ σ ∈ H, ρ σ x = x) ∧ ∃ n : ℕ, 0 < n ∧ n • x = 0}
  zero_mem' := ⟨fun σ _ => map_zero _, 1, Nat.zero_lt_one, one_smul _ _⟩
  add_mem' := by
    rintro x y ⟨fx, m, hm, hx⟩ ⟨fy, n, hn, hy⟩
    refine ⟨fun σ hσ => by rw [map_add, fx σ hσ, fy σ hσ], m*n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul, mul_smul, hy, smul_zero, add_zero, smul_comm, hx, smul_zero]
  neg_mem' := by
    rintro x ⟨fx, n, hn, hx⟩
    exact ⟨fun σ hσ => by rw [map_neg, fx σ hσ], n, hn, by rw [smul_neg, hx, neg_zero]⟩

def fixedAt (h : ℕ) (x : A) : Prop :=
  ∀ σ ∈ Subgroup.derivedSeries G h, ρ σ x = x

theorem fixedAt_of_surjective {D : Type*} [Group D] (f : G →* D)
    (hf : Function.Surjective f) (h : ℕ) {x : A} (hx : fixedAt ρ h x)
    {V : Type*} (v : V) (act : D → V → V)
    (equivariant : ∀ σ, ρ σ x = x → act (f σ) v = v) :
    ∀ u ∈ Subgroup.derivedSeries D h, act u v = v := by
  intro u hu
  rw [← Subgroup.map_derivedSeries_eq hf h] at hu
  obtain ⟨σ, hσ, rfl⟩ := hu
  exact equivariant σ (hx σ hσ)

theorem primary_killed {p e h : ℕ} (hp : p.Prime)
    (depth : ∀ n : ℕ, ∀ x : A, addOrderOf x = p^n → fixedAt ρ h x → n ≤ e)
    (k : ℕ) (x : A) (hx : (p^k) • x = 0) (hf : fixedAt ρ h x) :
    (p^e) • x = 0 := by
  obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  rw [hn]
  exact pow_dvd_pow _ (depth n x hn hf)

end Q473.Main
