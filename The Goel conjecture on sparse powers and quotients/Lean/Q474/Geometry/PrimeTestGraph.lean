import Q474.Geometry.PrimeTestSound
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.IsIntegral

namespace Q474.Geometry
open MvPolynomial
noncomputable section

variable {K E ι σ : Type} [Field K] [Field E] [Algebra K E]

theorem prime_test_graph (f : MvPolynomial ι K →ₐ[K] E)
    (v : MvPolynomial σ K →ₐ[K] E) (p q : MvPolynomial σ K)
    (a : ι → MvPolynomial σ K) (hp : Prime p)
    (hker : RingHom.ker v = Ideal.span {p}) (hq : v q ≠ 0)
    (ha : ∀ i, v (a i) = f (X i) * v q) :
    ∃ (J : Ideal (MvPolynomial (Option σ) K))
      (g : MvPolynomial ι K →ₐ[K] MvPolynomial (Option σ) K),
      rename some q * X none - 1 ∈ J ∧ Prime p ∧
      J.comap (rename some : MvPolynomial σ K →ₐ[K] _) = Ideal.span {p} ∧
      J.comap g = RingHom.ker f := by
  let w : Option σ → E := fun j => Option.elim j (v q)⁻¹ (fun i => v (X i))
  let u : MvPolynomial (Option σ) K →ₐ[K] E := aeval w
  have hu (b : MvPolynomial σ K) : u (rename some b) = v b := by
    change aeval w (rename some b) = v b
    rw [aeval_rename]
    exact DFunLike.congr_fun (aeval_unique v).symm b
  have hx : u (X none) = (v q)⁻¹ := by rw [show u = aeval w from rfl, aeval_X]; rfl
  let g : MvPolynomial ι K →ₐ[K] MvPolynomial (Option σ) K :=
    aeval (fun i => rename some (a i) * X none)
  have hg : u.comp g = f := by
    ext i
    simp only [AlgHom.comp_apply, g, aeval_X, map_mul, hu, hx, ha, mul_inv_cancel_right₀ hq]
  refine ⟨RingHom.ker u, g, ?_, hp, ?_, ?_⟩
  · rw [RingHom.mem_ker, map_sub, map_mul, hu, hx, map_one, mul_inv_cancel₀ hq, sub_self]
  · rw [← hker]
    ext b
    change u (rename some b) = 0 ↔ v b = 0
    rw [hu]
  · ext b
    change u.comp g b = 0 ↔ f b = 0
    rw [hg]

theorem prime_test_minpoly [Algebra (MvPolynomial σ K) E]
    [IsScalarTower K (MvPolynomial σ K) E] [Module.IsTorsionFree (MvPolynomial σ K) E]
    (f : MvPolynomial ι K →ₐ[K] E) (z : E) (hz : IsIntegral (MvPolynomial σ K) z)
    (q : Polynomial (MvPolynomial σ K)) (a : ι → Polynomial (MvPolynomial σ K))
    (hq : Polynomial.aeval z q ≠ 0)
    (ha : ∀ i, Polynomial.aeval z (a i) = f (X i) * Polynomial.aeval z q) :
    ∃ (J : Ideal (MvPolynomial (Option (Option σ)) K))
      (q p : MvPolynomial (Option σ) K)
      (g : MvPolynomial ι K →ₐ[K] MvPolynomial (Option (Option σ)) K),
      rename some q * X none - 1 ∈ J ∧ Prime p ∧
      J.comap (rename some : MvPolynomial (Option σ) K →ₐ[K] _) = Ideal.span {p} ∧
      J.comap g = RingHom.ker f := by
  let e := optionEquivLeft K σ
  let v : MvPolynomial (Option σ) K →ₐ[K] E :=
    ((Polynomial.aeval z : Polynomial (MvPolynomial σ K) →ₐ[MvPolynomial σ K] E).restrictScalars K).comp e.toAlgHom
  let p := e.symm (minpoly (MvPolynomial σ K) z)
  have hv (b : Polynomial (MvPolynomial σ K)) : v (e.symm b) = Polynomial.aeval z b := by
    change Polynomial.aeval z (e (e.symm b)) = _
    rw [e.apply_symm_apply]
  have hp : p ≠ 0 := by
    exact (map_ne_zero_iff e.symm e.symm.injective).mpr (minpoly.ne_zero hz)
  have hk : RingHom.ker v = Ideal.span {p} := by
    ext b
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change Polynomial.aeval z (e b) = 0 ↔ e.symm (minpoly (MvPolynomial σ K) z) ∣ b
    rw [minpoly.isIntegrallyClosed_dvd_iff hz]
    constructor
    · intro h
      simpa using map_dvd e.symm h
    · intro h
      simpa using map_dvd e h
  have hprime : Prime p := by
    rw [← Ideal.span_singleton_prime hp, ← hk]
    exact RingHom.ker_isPrime v
  obtain ⟨J, g, h⟩ := prime_test_graph f v p (e.symm q) (fun i => e.symm (a i))
    hprime hk (by rw [hv]; exact hq) (by intro i; rw [hv, hv, ha])
  exact ⟨J, e.symm q, p, g, h⟩

end
end Q474.Geometry

