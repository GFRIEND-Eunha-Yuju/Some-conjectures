import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Q474.Arithmetic.Evaluation

/-! Projection to the identity coset is linear over the original group algebra. -/
namespace Q474.Arithmetic
open MonoidAlgebra
variable {R Γ Δ : Type*} [CommRing R] [CommGroup Γ] [CommGroup Δ]

theorem embed_term (χ : Γ →* Δ) (γ : Γ) (c : R) :
    mapDomainRingHom R χ (single γ c) = single (χ γ) c := by
  change mapDomain χ (single γ c) = _
  rw [mapDomain_single]

theorem project_term_mul (χ : Γ →* Δ) (hχ : Function.Injective χ)
    (γ : Γ) (c : R) (H : MonoidAlgebra R Δ) :
    comapDomain χ hχ (single (χ γ) c * H) =
      single γ c * comapDomain χ hχ H := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  simp [coeff_single_mul_apply]

theorem project_product (χ : Γ →* Δ) (hχ : Function.Injective χ)
    (P : MonoidAlgebra R Γ) (H : MonoidAlgebra R Δ) :
    comapDomain χ hχ (mapDomainRingHom R χ P * H) =
      P * comapDomain χ hχ H := by
  change comapDomainAddMonoidHom χ hχ (mapDomainRingHom R χ P * H) = _
  rw [← sum_coeff_single P]
  simp only [Finsupp.sum, map_sum, Finset.sum_mul, embed_term]
  apply Finset.sum_congr rfl
  intro γ _
  exact project_term_mul χ hχ γ _ H

theorem project_embedding (χ : Γ →* Δ) (hχ : Function.Injective χ)
    (P : MonoidAlgebra R Γ) :
    comapDomain χ hχ (mapDomainRingHom R χ P) = P := by
  change comapDomainAddMonoidHom χ hχ (mapDomainRingHom R χ P) = _
  rw [← sum_coeff_single P]
  simp only [Finsupp.sum, map_sum, embed_term]
  apply Finset.sum_congr rfl
  intro γ _
  exact comapDomain_single_map χ hχ γ _

theorem embedded_dvd_iff (χ : Γ →* Δ) (hχ : Function.Injective χ)
    (G F : MonoidAlgebra R Γ) :
    mapDomainRingHom R χ G ∣ mapDomainRingHom R χ F ↔ G ∣ F := by
  constructor
  · rintro ⟨H, h⟩
    exact ⟨comapDomain χ hχ H, by
      rw [← project_product, ← h, project_embedding]⟩
  · rintro ⟨H, h⟩
    exact ⟨mapDomainRingHom R χ H, by rw [h, map_mul]⟩

variable {K : Type*} [Field K]

theorem eval_embedding (χ : Γ →* Δ) (b : Δ →* K) (m : ℕ)
    (P : MonoidAlgebra (Polynomial K) Γ) :
    recurrenceEval b m (mapDomainRingHom (Polynomial K) χ P) =
      recurrenceEval (b.comp χ) m P := by
  rw [← sum_coeff_single P]
  simp only [Finsupp.sum, map_sum, embed_term]
  apply Finset.sum_congr rfl
  intro γ _
  unfold recurrenceEval
  rw [orbitEval_single, orbitEval_single]
  rfl

end Q474.Arithmetic
