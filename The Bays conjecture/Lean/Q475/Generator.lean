import Q475.GeneratorBasis
import Q475.GeneratorClear
import Q475.GeneratorIndependent
import Q475.GeneratorExp

namespace Q475

/-- A common denominator works for every point of the original subgroup. -/
theorem generator_representation {n : ℕ} (Λ : AddSubgroup (Fin n → ℂ))
    (hfg : Λ.FG) (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) :
    ∃ (r : ℕ) (β : Fin r → ℂ),
      LinearIndependent ℚ (Fin.cons (2 * Real.pi * Complex.I : ℂ) β) ∧
      (∀ j, IsAlgebraic ℚ (Complex.exp (β j))) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ x ∈ Λ,
        ∃ M : Fin n → Fin r → ℤ, ∃ k : Fin n → ℤ, ∀ i,
          (N : ℂ) * x i = (∑ j, (M i j : ℂ) * β j) +
            (k i : ℂ) * (2 * Real.pi * Complex.I) := by
  classical
  obtain ⟨S, hS, hfin⟩ := (AddSubgroup.fg_iff Λ).mp hfg
  let s := hfin.toFinset
  have hs : AddSubgroup.closure (↑s : Set (Fin n → ℂ)) = Λ := by
    simpa [s] using hS
  let u := s.biUnion fun x => Finset.univ.image x
  have hu : ∀ z ∈ u, IsAlgebraic ℚ (Complex.exp z) := by
    intro z hz
    obtain ⟨x, hx, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    apply halg x _ i
    rw [← hs]
    exact AddSubgroup.subset_closure hx
  obtain ⟨r, β, hli, ha, hspan⟩ := generator_basis u hu
  refine ⟨r, β, hli, ha, ?_⟩
  rw [← hs]
  apply generator_clear s β
  intro x hx i
  exact hspan (x i) (Finset.mem_biUnion.mpr
    ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)

theorem generator_exp_div_independent {r : ℕ} (β : Fin r → ℂ)
    (hβ : LinearIndependent ℚ (Fin.cons (2 * Real.pi * Complex.I : ℂ) β))
    (N : ℕ) (hN : 0 < N) (u : Fin r → ℤ) (d : ℕ) (hd : 0 < d)
    (hu : (∏ j, Complex.exp (β j / (N : ℂ)) ^ u j) ^ d = 1) :
    ∀ j, u j = 0 := by
  apply generator_exp_independent β hβ u d hd
  have hprod := generator_prod_div_pow β N hN u
  rw [← hprod, ← pow_mul, mul_comm N d, pow_mul, hu, one_pow]

end Q475
