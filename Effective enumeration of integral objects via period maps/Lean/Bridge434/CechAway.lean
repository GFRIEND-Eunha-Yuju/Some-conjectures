import InertiaLocal

namespace Bridge434.Cech

open Bridge434.Inertia
universe u
noncomputable section
set_option maxHeartbeats 1600000
variable {R D F A : Type u} [CommRing R] [CommRing D] [Field F] [CommRing A]
  [Algebra D F]

def away (D : Type u) [CommRing D] (F : Type u) [Field F] [Algebra D F]
    (s : D) : Subalgebra D F where
  carrier := {x | ∃ n : ℕ, ∃ a : D, algebraMap D F (s^n) * x = algebraMap D F a}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨n, a, ha⟩ ⟨m, b, hb⟩
    refine ⟨n+m, s^m*a + s^n*b, ?_⟩
    rw [pow_add, map_mul, map_add, map_mul, map_mul, ← ha, ← hb]
    ring
  mul_mem' := by
    rintro x y ⟨n, a, ha⟩ ⟨m, b, hb⟩
    refine ⟨n+m, a*b, ?_⟩
    rw [pow_add, map_mul, map_mul, ← ha, ← hb]
    ring
  algebraMap_mem' := fun a => ⟨0, a, by simp⟩

theorem away_localization [IsDomain D] (hinj : Function.Injective (algebraMap D F))
    (s : D) (hs : s ≠ 0) : IsLocalization.Away s (away D F s) := by
  change IsLocalization (Submonoid.powers s) (away D F s)
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, n, rfl⟩
    have hn : algebraMap D F (s ^ n) ≠ 0 := by
      intro h
      exact pow_ne_zero n hs (hinj (h.trans (map_zero _).symm))
    let b : away D F s := ⟨(algebraMap D F (s ^ n))⁻¹, n, 1, by
      rw [map_one, mul_inv_cancel₀ hn]⟩
    have hb : algebraMap D (away D F s) (s ^ n) * b = 1 :=
      Subtype.ext (mul_inv_cancel₀ hn)
    exact ⟨⟨_, b, hb, (mul_comm _ _).trans hb⟩, rfl⟩
  · intro z
    obtain ⟨n, a, ha⟩ := z.property
    exact ⟨(a, ⟨s^n, n, rfl⟩), Subtype.ext ((mul_comm _ _).trans ha)⟩
  · intro x y h
    have he : x = y := hinj (congrArg Subtype.val h)
    exact ⟨1, by rw [he]⟩

theorem away_integral {s : D} {x : F} (hx : x ∈ away D F s)
    {p : Ideal D} [hp : p.IsPrime] (hs : s ∉ p) : integralAt p x := by
  obtain ⟨n, a, ha⟩ := hx
  exact ⟨s^n, fun h => hs (hp.mem_of_pow_mem _ h), a, ha⟩

theorem away_mul {s t : D} {x : F} (hx : x ∈ away D F s) :
    x ∈ away D F (s*t) := by
  obtain ⟨n, a, ha⟩ := hx
  refine ⟨n, t^n*a, ?_⟩
  rw [mul_pow, map_mul, map_mul, ← ha]
  ring

theorem common_denominator (φ : A → F) (p : Ideal D) [hp : p.IsPrime]
    (S : Finset A) (h : ∀ z ∈ S, integralAt p (φ z)) :
    ∃ s : D, s ∉ p ∧ ∀ z ∈ S, φ z ∈ away D F s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, hp.one_notMem, by simp⟩
  | @insert z S hz ih =>
    obtain ⟨s, hs, hS⟩ := ih (fun w hw => h w (Finset.mem_insert_of_mem hw))
    obtain ⟨t, ht, a, ha⟩ := h z (Finset.mem_insert_self _ _)
    refine ⟨s*t, hp.mul_notMem hs ht, ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rw [mul_comm]
      exact away_mul (s := t) ⟨1, a, by simpa using ha⟩
    · exact away_mul (hS w hw)

#print axioms common_denominator
#print axioms away_localization
end
end Bridge434.Cech

