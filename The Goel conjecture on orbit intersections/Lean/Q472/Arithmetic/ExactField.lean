import Q472.Arithmetic.Catalog

/-!
# Field identities for the integer catalog

For a splitting field conjugation restricts to a rational automorphism.
Testing all rational endomorphisms therefore covers every conjugate at
once. The annihilator identities in this file are over the input field,
without a sign test or equality test in the complex numbers.
-/

namespace Q472.Arithmetic.ExactField

open NumberField Q472.Arithmetic.Certificates

variable {K : Type*} [Field K] [NumberField K]

def Certified (entries : List ℤ) (x : K) : Prop :=
  ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.eval₂ (Int.castRingHom K) x = 0 ∧
    ∀ k ∈ f.support, f.coeff k ∈ entries

theorem mapped {entries : List ℤ} {x : K} (h : Certified entries x) (σ : K →+* ℂ) :
    Annihilator (Catalog.limit entries) (σ x) := by
  obtain ⟨f, hf, hz, hc⟩ := h
  refine Catalog.annihilator f hf ?_ hc
  have he : (f.map (Int.castRingHom K)).eval x = 0 := by
    rw [Polynomial.eval_map, hz]
  have he' := congrArg σ he
  have heq : σ.comp (Int.castRingHom K) = Int.castRingHom ℂ := Subsingleton.elim _ _
  rw [← Polynomial.eval_map_apply, Polynomial.map_map, heq, Polynomial.eval_map, map_zero] at he'
  exact he'

theorem upper {entries : List ℤ} {n : ℕ} {x : K} (y : 𝓞 K)
    (hn : 0 < n) (hmem : (n : ℤ) ∈ entries) (he : (n : K) * x = (y : K))
    (hy : Certified entries (y : K)) : Upper (Catalog.limit entries) x :=
  Catalog.numerator y hn hmem he (mapped hy)

private noncomputable def conjugation : ℂ →ₐ[ℚ] ℂ where
  toRingHom := starRingEnd ℂ
  commutes' r := DFunLike.congr_fun
    (Subsingleton.elim ((starRingEnd ℂ).comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ)) r

theorem lower [Normal ℚ K] {entries : List ℤ} {x : Kˣ}
    (h : ∀ τ : K →ₐ[ℚ] K, Certified entries (((x : K) * τ (x : K) - 1)⁻¹)) :
    Lower (Catalog.limit entries) x := by
  intro σ
  letI : Algebra K ℂ := σ.toAlgebra
  letI : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hc : σ (conjugation.restrictNormal K (x : K)) = star (σ (x : K)) :=
    conjugation.restrictNormal_commutes K (x : K)
  have ha := mapped (h (conjugation.restrictNormal K)) σ
  rw [map_inv₀, map_sub, map_mul, map_one, hc] at ha
  exact ha

end Q472.Arithmetic.ExactField
