import Mathlib

namespace Q478.External

theorem positive_finite_matrix (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] :
    ∃ (m : ℕ) (L : Fin m → S), Submodule.span R (Set.range L) = ⊤ ∧
      (∀ u : S, ∃ C : Fin m → Fin m → R, ∀ a, u * L a = ∑ b, C a b • L b) ∧
      ∀ (T : Type*) [Ring T] [Nontrivial T] (φ : S →+* T), (fun a => φ (L a)) ≠ 0 := by
  obtain ⟨m, L, hL⟩ := Module.Finite.exists_fin (R := R) (M := S)
  have expand (s : S) : ∃ c : Fin m → R, ∑ b, c b • L b = s := by
    rw [← Submodule.mem_span_range_iff_exists_fun, hL]
    exact Submodule.mem_top
  refine ⟨m, L, hL, ?_, ?_⟩
  · intro u
    choose C hC using fun a => expand (u * L a)
    exact ⟨C, fun a => (hC a).symm⟩
  intro T _ _ φ he
  have hz (a : Fin m) : φ (L a) = 0 := congrFun he a
  obtain ⟨c, hc⟩ := expand 1
  have h := congrArg φ hc
  simp only [map_sum, Algebra.smul_def, map_mul, hz, mul_zero, Finset.sum_const_zero,
    map_one] at h
  exact zero_ne_one h

#print axioms positive_finite_matrix
end Q478.External
