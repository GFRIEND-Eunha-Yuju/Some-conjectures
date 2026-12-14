import Q474.Geometry.VolumeAssociated
import Q474.Geometry.DifferentialTransfer
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry

set_option maxHeartbeats 1800000 in
theorem volume_certificate {X : Scheme.{0}} [IsIntegral X]
    {K : Type} [Field K] {π : X ⟶ Sp K} {D : Set X} {n : ℕ}
    (h : SNCN π D n) (s : X.Raw) (hs : (logCotangent π D).detLine.Reg s)
    (x : X) (z : Fin n → X.Os x) (hz : π.Chart x z)
    (d : X.Os x) (u : Matrix (Fin n) (Fin n) (X.Os x)) (f : Fin n → X.Fn)
    (hf : ∀ i, f i ≠ 0)
    (hv : X.atGen h.sectionIncl * h.dim.genericVolume f = (∏ i, f i) * X.atGen s) :
    letI := π.spFn.toAlgebra
    (∀ j, X.toFn x d • KaehlerDifferential.D K X.Fn (X.toFn x (z j)) =
      ∑ i, X.toFn x (u i j) • dlog K (f i)) →
    Ideal.span {d ^ n} * Ideal.span {boundarySection D x} =
      Ideal.span {s x} * Ideal.span {u.det} := by
  let _ := π.spFn.toAlgebra
  intro he
  rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]
  apply Ideal.span_singleton_eq_span_singleton.mpr
  apply volume_associated h s hs x z hz
  rw [RingHom.map_det]
  exact volume_minor h f (X.toFn x ∘ z) (X.atGen s) (X.toFn x d)
    ((X.toFn x).mapMatrix u) hf hv he

end Q474.Geometry
