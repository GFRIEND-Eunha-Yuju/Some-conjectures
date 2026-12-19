import JacRaw
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace Bridge434.Jac

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
  {ι : Type*} {n : ℕ}

theorem rawVolume_chart (h : SmoothN π n) (t : ι → X.Raw) (i : ι)
    (b : Fin n → ι) (x : X) (ht : t i x = 1) :
    rawVolume h t (fun j => (i, b j)) x = h.volume x (fun j => t (b j) x) := by
  have hone : cotangent.dx π x 1 = 0 := by
    have hmul : cotangent.dx π x (1 * 1) =
        (1 : X.Os x) • cotangent.dx π x 1 + (1 : X.Os x) • cotangent.dx π x 1 :=
      ((cotangent.family π).diff.stalk x).dx_mul 1 1
    simp only [one_mul, one_smul] at hmul
    exact add_left_cancel (hmul.symm.trans (add_zero _).symm)
  change h.cot.volume x (fun j => rawOmega π t (i, b j) x) = h.cot.volume x
    (fun j => cotangent.dx π x (t (b j) x))
  apply congrArg (h.cot.volume x)
  funext j
  simp only [rawOmega, ht, hone, one_smul, smul_zero, sub_zero]

theorem isUnit_rawVolume (h : SmoothN π n) (s t : ι → X.Raw) (i : ι)
    (b : Fin n → ι) (x : X) (hi : IsUnit (s i x)) (ht : t i x = 1)
    (hs : ∀ j, s j x = s i x * t j x)
    (hz : π.Chart x (fun j => t (b j) x)) :
    IsUnit (rawVolume h s (fun j => (i, b j)) x) := by
  rw [rawVolume_scale h s t i _ x hs, rawVolume_chart h t i b x ht]
  exact (hi.pow (2 * n)).mul (h.volume_chart hz)

end Bridge434.Jac
