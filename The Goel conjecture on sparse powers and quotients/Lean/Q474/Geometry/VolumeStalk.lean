import Q474.Geometry.VolumeIdentity
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
theorem volume_toFn {X : Scheme.{0}} [IsIntegral X]
    {K : Type} [Field K] {π : X ⟶ Sp K} {D : Set X} {n : ℕ}
    (h : SNCN π D n) (x : X) (z : Fin n → X.Os x) :
    X.toFn x (h.volume x z) = (logCotangent π D).detLine.coeff x *
      (X.atGen h.sectionIncl * h.dim.genericVolume (X.toFn x ∘ z)) := by
  choose t ht he using fun i => X.exists_regAt (z i)
  let v : X.Raw := fun y => h.dim.volume y (fun i => t i y)
  have hv : (canonical π).RegAt x v :=
    h.dim.cot.regAt_volume fun i => cotangent.regAt_dx π (ht i)
  have hr := (h.cuts.reg x).mul hv
  rw [div_mul_cancel] at hr
  have hg : X.toFn x ∘ z = fun i => t i (genericPoint X) := by
    funext i
    rw [Function.comp_apply, ← he i]
    exact (ht i).toFn
  rw [hg, ← show (fun i => t i x) = z from funext he,
    h.volume_incl]
  exact hr.toFn


end Q474.Geometry
