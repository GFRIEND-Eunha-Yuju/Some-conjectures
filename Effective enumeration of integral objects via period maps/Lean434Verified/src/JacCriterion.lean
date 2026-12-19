import JacMinor
import JacRank

namespace Bridge434.Jac

open MvPolynomial

variable {K L σ ι τ : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype σ] [Fintype ι] [DecidableEq σ]

noncomputable def gradientMatrix (g : ι → MvPolynomial σ K) (x : σ → L) :
    Matrix ι σ L := Matrix.of fun i j => aeval x (pderiv j (g i))

/-- The test is valid over any chosen extension. Its geometric use takes
an algebraic closure and supplies generators for the conormal space. -/
theorem jacobian_criterion (p : τ → MvPolynomial σ K) (g : ι → MvPolynomial σ K)
    (k : ℕ) :
    (¬ ∃ x : σ → L, (∀ t, aeval x (p t) = 0) ∧
      ∀ (a : Fin k → ι) (b : Fin k → σ), aeval x (minorPoly g a b) = 0) ↔
    ∀ x : σ → L, (∀ t, aeval x (p t) = 0) → k ≤ (gradientMatrix g x).rank := by
  constructor
  · intro h x hx
    apply (le_rank_iff_exists_minor (gradientMatrix g x) k).mpr
    by_contra hn
    refine h ⟨x, hx, fun a b => ?_⟩
    rw [aeval_minorPoly]
    by_contra hz
    exact hn ⟨a, b, hz⟩
  · rintro h ⟨x, hx, hz⟩
    obtain ⟨a, b, hm⟩ := (le_rank_iff_exists_minor (gradientMatrix g x) k).mp (h x hx)
    have he := hz a b
    rw [aeval_minorPoly] at he
    exact hm he

end Bridge434.Jac
