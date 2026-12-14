import Mathlib

/-! Cardinality of a group embedding into a finite p-group and into an isogeny kernel. -/

namespace Q473.DepthBridge

/-- The injection into Y forces a prime-power order. The injection into K
makes this order a divisor of the size of K. -/
theorem exists_card_pow_dvd {p n : ℕ} (hp : p.Prime) {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (hY : Nat.card Y = p ^ n) (f : X →+ Y) (hf : Function.Injective f)
    (j : Y →+ Z) (hj : Function.Injective j) (K : AddSubgroup Z)
    (hK : (K : Set Z).Finite) (hmem : ∀ u, j (f u) ∈ K) :
    ∃ a : ℕ, Nat.card X = p ^ a ∧ p ^ a ∣ (K : Set Z).ncard := by
  have hdiv : Nat.card X ∣ p ^ n := hY ▸ AddSubgroup.card_dvd_of_injective f hf
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  refine ⟨a, ha, ?_⟩
  letI : Finite K := hK.to_subtype
  let r : X →+ K := (j.comp f).codRestrict K hmem
  have hr : Function.Injective r := by
    intro u v huv
    exact hf (hj (congrArg (fun z : K => (z : Z)) huv))
  rw [← ha, ← Nat.card_coe_set_eq]
  exact AddSubgroup.card_dvd_of_injective r hr

/-- The fixed part of the kernel is finite when killed by m and the fixed
m-torsion is finite. No finiteness assumption on the ambient group is needed. -/
theorem exists_card_pow_dvd_fixed_kernel {p n : ℕ} (hp : p.Prime) {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (hY : Nat.card Y = p ^ n) (f : X →+ Y) (hf : Function.Injective f)
    (j : Y →+ Z) (hj : Function.Injective j) {T : Type*} [Ring T] [Module T Z]
    (e x : T) (m : ℕ) (hfinite : {z : Z | e • z = z ∧ m • z = 0}.Finite)
    (hxy : ∀ z : Z, e • z = z ∧ x • z = 0 → m • z = 0)
    (hmem : ∀ u, e • j (f u) = j (f u) ∧ x • j (f u) = 0) :
    ∃ a : ℕ, Nat.card X = p ^ a ∧ p ^ a ∣ {z : Z | e • z = z ∧ x • z = 0}.ncard := by
  let K : AddSubgroup Z :=
    { carrier := {z : Z | e • z = z ∧ x • z = 0}
      zero_mem' := ⟨smul_zero e, smul_zero x⟩
      add_mem' := by
        rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
        exact ⟨by rw [smul_add, hu, hv], by rw [smul_add, hu', hv', add_zero]⟩
      neg_mem' := by
        rintro u ⟨hu, hu'⟩
        exact ⟨by rw [smul_neg, hu], by rw [smul_neg, hu', neg_zero]⟩ }
  have hK : (K : Set Z).Finite := hfinite.subset fun z hz => ⟨hz.1, hxy z hz⟩
  exact exists_card_pow_dvd hp hY f hf j hj K hK hmem

end Q473.DepthBridge
