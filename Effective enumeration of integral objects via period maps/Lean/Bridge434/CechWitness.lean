import CechFactor
import CechCover
import CechOpenBase

open AlgebraicGeometry CategoryTheory NumberField
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
variable {K A : Type u} [Field K] [NumberField K] [CommRing A] [Algebra (𝓞 K) A]
  {B : Scheme.{u}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
  (q : Spec (CommRingCat.of A) ⟶ B) (S : Finset A)

/-- A good prime in one factor over the given point of the open base. -/
structure Witness (v : B) where
  L : Type u
  [field : Field L]
  [nf : NumberField L]
  [alg : Algebra K L]
  point : A →ₐ[𝓞 K] L
  prime : PrimeSpectrum (𝓞 L)
  above : affineMap (𝓞 K) (𝓞 L) prime = j v
  unramified : prime.asIdeal.ramificationIdx (𝓞 K) = 1
  integral : prime ∈ integralLocus point S

attribute [instance] Witness.field Witness.nf Witness.alg

theorem chart_above (hq : q ≫ j = affineMap (𝓞 K) A)
    (hS : Algebra.adjoin (𝓞 K) (S : Set A) = ⊤)
    (v : B) (w : Witness j S v) :
    ∃ s : 𝓞 w.L, s ∉ w.prime.asIdeal ∧
      ∃ ψ : Spec (CommRingCat.of (away (𝓞 w.L) w.L s)) ⟶ Spec (CommRingCat.of A),
        Etale (ψ ≫ q) ∧ (∃ x, (ψ ≫ q) x = v) ∧
        pointMap (awayMap (F := w.L) (R := 𝓞 K) s) ≫ ψ = pointMap w.point := by
  obtain ⟨s, hs, _, he, ⟨x, hx⟩, ψ, ho, hg⟩ :=
    factor_chart w.point S hS w.prime w.integral w.unramified
  have hc : ψ ≫ q ≫ j = affineMap (𝓞 K) (away (𝓞 w.L) w.L s) := by rw [hq, ho]
  have het : Etale (ψ ≫ q ≫ j) := by rw [hc]; exact he
  have hv : (ψ ≫ q ≫ j) x = j v := by rw [hc, hx, w.above]
  refine ⟨s, hs, ψ, ?_, ⟨x, ?_⟩, hg⟩
  · exact etale_of_open_base j q ψ
  · exact point_of_open_base j q ψ x v hv

end
end Bridge434.Cech

