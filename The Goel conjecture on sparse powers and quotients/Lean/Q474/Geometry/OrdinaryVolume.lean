import Q474.Geometry.GenericVolumeFrame

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    {π : X ⟶ Sp K} {n : ℕ} (h : SmoothN π n)

theorem ordinary_volume_toFn (x : X) (z : Fin n → X.Os x) :
    X.toFn x (h.volume x z) =
      (canonical π).coeff x * h.genericVolume (X.toFn x ∘ z) := by
  choose t ht he using fun i => X.exists_regAt (z i)
  let v : X.Raw := fun y => h.volume y (fun i => t i y)
  have hv : (canonical π).RegAt x v :=
    h.cot.regAt_volume fun i => cotangent.regAt_dx π (ht i)
  have hg : X.toFn x ∘ z = fun i => t i (genericPoint X) := by
    funext i
    rw [Function.comp_apply,← he i]
    exact (ht i).toFn
  rw [hg,← show (fun i => t i x) = z from funext he]
  exact hv.toFn

theorem ordinary_volume_change (x : X) (z : Fin n → X.Os x)
    (d : X.Os x) (A : Matrix (Fin n) (Fin n) (X.Os x)) (w : Fin n → X.Fn) :
    letI := π.spFn.toAlgebra
    (∀ j, X.toFn x d • KaehlerDifferential.D K X.Fn (X.toFn x (z j)) =
      ∑ i, X.toFn x (A i j) • dlog K (w i)) →
    X.toFn x (h.volume x z * d ^ n) =
      (canonical π).coeff x * (X.toFn x A.det * genericVolumeFrame h w) := by
  let _ := π.spFn.toAlgebra
  intro he
  rw [map_mul,map_pow,ordinary_volume_toFn,mul_assoc,mul_comm (h.genericVolume _),
    RingHom.map_det]
  exact congrArg ((canonical π).coeff x * ·)
    (genericVolumeFrame_change h w (X.toFn x ∘ z) (X.toFn x d)
      ((X.toFn x).mapMatrix A) he)

end Q474.Geometry
