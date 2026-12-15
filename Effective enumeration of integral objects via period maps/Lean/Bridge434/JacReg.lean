import JacRaw

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open Filter Topology

namespace Bridge434.Jac

variable {X S : Scheme.{0}} {ι : Type*} {n : ℕ} {π : X ⟶ S}

theorem regAt_rawOmega (π : X ⟶ S) (t : ι → X.Raw) (p : ι × ι)
    (x : X) (ht : ∀ j, X.RegAt x (t j)) :
    (cotangent π).RegAt x (rawOmega π t p) := by
  have reg (a b : ι) : (cotangent π).RegAt x
      (fun y => t a y • cotangent.dx π y (t b y)) :=
    (X.regAt_𝒪.mpr (ht a)).smul (cotangent.regAt_dx π (ht b))
  exact (reg p.1 p.2).sub (reg p.2 p.1)

theorem regAt_rawVolume (h : SmoothN π n) (t : ι → X.Raw) (I : Fin n → ι × ι)
    (x : X) (ht : ∀ j, X.RegAt x (t j)) :
    (cotangent π).detLine.RegAt x (rawVolume h t I) :=
  h.cot.regAt_volume (t := fun j => rawOmega π t (I j))
    (fun j => regAt_rawOmega π t (I j) x ht)

theorem regAt_rawVolume_twist (h : SmoothN π n) (H : X.Line)
    (s t : ι → X.Raw) (i : ι) (I : Fin n → ι × ι) (x : X)
    (ht : ∀ j, X.RegAt x (t j)) (hi : H.RegAt x (s i))
    (hs : ∀ᶠ y in 𝓝 x, ∀ j, s j y = s i y * t j y) :
    ((cotangent π).detLine * H ^ (2 * n)).RegAt x (rawVolume h s I) := by
  apply ((regAt_rawVolume h t I x ht).mul (hi.pow (2 * n))).congr
  refine hs.mono fun y hy => ?_
  rw [Pi.mul_apply, Pi.pow_apply, mul_comm, rawVolume_scale h s t i I y hy]

end Bridge434.Jac
