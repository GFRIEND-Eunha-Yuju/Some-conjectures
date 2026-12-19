import CechSection
import Mathlib

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1400
variable {R D F A : Type u} [CommRing R] [CommRing D] [Field F] [CommRing A]
  [Algebra D F] [Algebra R D] [Algebra R F] [IsScalarTower R D F] [Algebra R A]
  (φ : A →ₐ[R] F) (S : Finset A)

def affineMap (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R B))

def pointMap {B : Type u} [CommRing B] [Algebra R B] (ψ : A →ₐ[R] B) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom ψ.toRingHom)

theorem pointMap_over {B : Type u} [CommRing B] [Algebra R B] (ψ : A →ₐ[R] B) :
    pointMap ψ ≫ affineMap R A = affineMap R B := by
  unfold pointMap affineMap
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact ψ.commutes r

theorem pointMap_comp {B : Type u} [CommRing B] [Algebra R B] (ψ : A →ₐ[R] B)
    (ι : B →ₐ[R] F) (h : ι.comp ψ = φ) :
    pointMap ι ≫ pointMap ψ = pointMap φ := by
  unfold pointMap
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact DFunLike.congr_fun h r

theorem chart_near (hS : Algebra.adjoin R (S : Set A) = ⊤)
    (q : PrimeSpectrum D) (hq : q ∈ integralLocus φ S)
    (t : D) (ht : t ∉ q.asIdeal) :
    ∃ s : D, s ∉ q.asIdeal ∧ t ∣ s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum D)) ⊆ integralLocus φ S ∧
      ∃ ψ : Spec (CommRingCat.of (away D F s)) ⟶ Spec (CommRingCat.of A),
        ψ ≫ affineMap R A = affineMap R (away D F s) ∧
        pointMap (awayMap (F := F) (R := R) s) ≫ ψ = pointMap φ := by
  obtain ⟨s, hs, hd, hsub, ψ, he, _⟩ := section_near φ S hS q hq t ht
  exact ⟨s, hs, hd, hsub, pointMap ψ, pointMap_over ψ, pointMap_comp φ ψ _ he⟩

#print axioms chart_near
end
end Bridge434.Cech
