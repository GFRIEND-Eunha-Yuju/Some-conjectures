import Q474.Geometry.VolumeStalk
import Q474.Geometry.VolumeMinor
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
theorem volume_associated {X : Scheme.{0}} [IsIntegral X]
    {K : Type} [Field K] {π : X ⟶ Sp K} {D : Set X} {n : ℕ}
    (h : SNCN π D n) (s : X.Raw) (hs : (logCotangent π D).detLine.Reg s)
    (x : X) (z : Fin n → X.Os x) (hz : π.Chart x z) (d u : X.Os x)
    (he : X.toFn x d ^ n * (X.atGen h.sectionIncl *
      h.dim.genericVolume (X.toFn x ∘ z)) = X.atGen s * X.toFn x u) :
    Associated (d ^ n * boundarySection D x) (s x * u) := by
  have eq : d ^ n * h.volume x z = s x * u := by
    apply X.toFn_injective x
    rw [map_mul, map_pow, map_mul, volume_toFn, (hs x).toFn]
    rw [mul_left_comm, he, mul_assoc]
  have ha : Associated (boundarySection D x) (h.volume x z) := by
    rw [h.volume_incl]
    exact (h.associated_sectionIncl x).trans
      (associated_mul_unit_right _ _ (h.dim.volume_chart hz))
  rw [← eq]
  exact ha.mul_left _


end Q474.Geometry
