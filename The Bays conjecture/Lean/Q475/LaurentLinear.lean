import Q475.Ultra
import Q475.Laurent
import Q475.LaurentMinimal

open Filter

namespace Q475

/-- All proper nonempty subsums can be checked simultaneously on a set in U. -/
theorem laurent_eventually_minimal {ι A : Type} (U : Ultrafilter ι)
    (f : A → ι → ℂ) (T : Finset A)
    (he : (∑ a ∈ T, germHom U (f a)) = 0)
    (hmin : ∀ R : Finset A, R ⊂ T → R.Nonempty →
      (∑ a ∈ R, germHom U (f a)) ≠ 0) :
    ∀ᶠ i in (U : Filter ι), (∑ a ∈ T, f a i) = 0 ∧
      (∀ R : Finset A, R ⊂ T → R.Nonempty → (∑ a ∈ R, f a i) ≠ 0) := by
  classical
  have hall : ∀ᶠ i in (U : Filter ι), ∀ R ∈ T.powerset,
      R ⊂ T → R.Nonempty → (∑ a ∈ R, f a i) ≠ 0 := by
    rw [eventually_all_finset]
    intro R _
    by_cases hr : R ⊂ T ∧ R.Nonempty
    · have h := hmin R hr.1 hr.2
      rw [← map_sum, germHom_ne_zero] at h
      filter_upwards [h] with i hi
      exact fun _ _ => by simpa only [Finset.sum_apply] using hi
    · exact Eventually.of_forall fun _ hR hne => (hr ⟨hR, hne⟩).elim
  rw [← map_sum, germHom_eq_zero] at he
  filter_upwards [he, hall] with i hi hsub
  refine ⟨?_, fun R hR => hsub R (Finset.mem_powerset.mpr hR.1) hR⟩
  simpa only [Finset.sum_apply] using hi

/-- Multiplicative freeness excludes a minimal constant-coefficient relation.
Laurent puts one nontrivial difference in a finite set, hence its germ is constant. -/
theorem laurent_linear {ι : Type} {n r : ℕ} (H : LaurentConstant)
    (U : Ultrafilter ι) (χ : (Fin n → ℤ) → Ultra U)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0) (ζ : (Fin n → ℤ) → ℂ)
    (hformula : ∀ v, χ v = germHom U (fun i => ζ v * ∏ t, α t ^ (m i v t)))
    (hfree : ∀ v, v ≠ 0 → ∀ c : ℂ, χ v ≠ algebraMap ℂ (Ultra U) c)
    (h0 : χ 0 = 1) (hne : ∀ v, χ v ≠ 0) :
    ∀ (S : Finset (Fin n → ℤ)) (p : (Fin n → ℤ) → ℂ),
      (∃ u ∈ S, p u ≠ 0) → ∑ u ∈ S, algebraMap ℂ (Ultra U) (p u) * χ u ≠ 0 := by
  classical
  rintro S p ⟨u, hu, hp⟩ he
  have hterm : algebraMap ℂ (Ultra U) (p u) * χ u ≠ 0 := by
    refine mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ (Ultra U)).injective).mpr hp) ?_
    by_cases h : u = 0
    · rw [h, h0]
      exact one_ne_zero
    · exact hne u
  obtain ⟨T, hT, hsum, hmin, v, hv, w, hw, hvw⟩ :=
    laurent_minimal (fun a => algebraMap ℂ (Ultra U) (p a) * χ a) S ⟨u, hu, hterm⟩ he
  let f := fun (a : Fin n → ℤ) (i : ι) => p a * (ζ a * ∏ t, α t ^ (m i a t))
  have hf (a : Fin n → ℤ) : germHom U (f a) = algebraMap ℂ (Ultra U) (p a) * χ a := by
    rw [hformula]
    rfl
  have hev := laurent_eventually_minimal U f T
    (by simpa only [hf] using hsum)
    (by simpa only [hf] using hmin)
  obtain ⟨B, hB⟩ := laurent_constant_values H α hα ζ p T hT v w hv hw
  have hfinite : ∀ᶠ i in (U : Filter ι), ∃ c : ↥B,
      ζ (v - w) * ∏ t, α t ^ (m i (v - w) t) = c.val := by
    filter_upwards [hev] with i hi
    exact ⟨⟨_, hB (m i) hi.1 hi.2⟩, rfl⟩
  obtain ⟨c, hc⟩ := Ultrafilter.eventually_exists_iff.mp hfinite
  apply hfree (v - w) (sub_ne_zero.mpr hvw) c.val
  rw [hformula, ← germHom_const, germHom_eq]
  exact hc

end Q475
