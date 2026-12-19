import CechChart
import CechEtaleLocus
import CechEtaleShrink
import CechSpec

open AlgebraicGeometry CategoryTheory NumberField
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1800
variable {K L A : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [CommRing A] [Algebra (𝓞 K) A]
  (φ : A →ₐ[𝓞 K] L) (S : Finset A)

theorem factor_chart (hS : Algebra.adjoin (𝓞 K) (S : Set A) = ⊤)
    (q : PrimeSpectrum (𝓞 L)) (hq : q ∈ integralLocus φ S)
    (he : q.asIdeal.ramificationIdx (𝓞 K) = 1) :
    ∃ s : 𝓞 L, s ∉ q.asIdeal ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (𝓞 L))) ⊆ integralLocus φ S ∧
      Etale (affineMap (𝓞 K) (away (𝓞 L) L s)) ∧
      (∃ x, affineMap (𝓞 K) (away (𝓞 L) L s) x = affineMap (𝓞 K) (𝓞 L) q) ∧
      ∃ ψ : Spec (CommRingCat.of (away (𝓞 L) L s)) ⟶ Spec (CommRingCat.of A),
        ψ ≫ affineMap (𝓞 K) A = affineMap (𝓞 K) (away (𝓞 L) L s) ∧
        pointMap (awayMap (F := L) (R := 𝓞 K) s) ≫ ψ = pointMap φ := by
  obtain ⟨t, ht, het⟩ := exists_etale_away_of_ramificationIdx_eq_one (K := K) q.asIdeal he
  obtain ⟨s, hs, hd, hsub, hψ⟩ := chart_near φ S hS q hq t ht
  have hn : s ≠ 0 := fun h => hs (h.symm ▸ q.asIdeal.zero_mem)
  letI := away_localization (IsFractionRing.injective (𝓞 L) L) s hn
  letI : Algebra.Etale (𝓞 K) (Localization.Away t) := het
  letI := etale_away_of_dvd (R := 𝓞 K) hd (away (𝓞 L) L s)
  obtain ⟨hE, hx⟩ := away_spec_etale (𝓞 K) (away (𝓞 L) L s) s q hs
  exact ⟨s, hs, hsub, hE, hx, hψ⟩

#print axioms factor_chart
end
end Bridge434.Cech
