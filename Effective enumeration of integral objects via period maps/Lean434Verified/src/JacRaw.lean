import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace Bridge434.Jac

noncomputable section

variable {X S : Scheme.{0}} {ι : Type*} {n : ℕ}

def rawOmega (π : X ⟶ S) (s : ι → X.Raw) (p : ι × ι) (x : X) :
    cotangent π x :=
  s p.1 x • cotangent.dx π x (s p.2 x) -
    s p.2 x • cotangent.dx π x (s p.1 x)

def rawVolume {π : X ⟶ S} (h : SmoothN π n) (s : ι → X.Raw)
    (I : Fin n → ι × ι) : X.Raw :=
  fun x => h.cot.volume x (fun j => rawOmega π s (I j) x)

theorem rawOmega_scale (π : X ⟶ S) (s t : ι → X.Raw) (i : ι) (p : ι × ι) (x : X)
    (hs : ∀ j, s j x = s i x * t j x) :
    rawOmega π s p x = (s i x)^2 • rawOmega π t p x := by
  have leibniz (a b : X.Os x) :
      cotangent.dx π x (a * b) =
        a • cotangent.dx π x b + b • cotangent.dx π x a :=
    ((cotangent.family π).diff.stalk x).dx_mul a b
  unfold rawOmega
  rw [hs p.1, hs p.2, leibniz, leibniz, smul_add, smul_add, smul_sub]
  simp only [← mul_smul, pow_two, mul_left_comm, mul_comm,
    add_sub_add_right_eq_sub]

theorem rawVolume_scale {π : X ⟶ S} (h : SmoothN π n) (s t : ι → X.Raw) (i : ι)
    (I : Fin n → ι × ι) (x : X) (hs : ∀ j, s j x = s i x * t j x) :
    rawVolume h s I x = (s i x)^(2 * n) * rawVolume h t I x := by
  unfold rawVolume
  refine Eq.trans (congrArg (h.cot.volume x)
    (funext fun j => rawOmega_scale π s t i (I j) x hs)) ?_
  refine Eq.trans ((h.cot.volume x).map_smul_univ (fun _ : Fin n => (s i x)^2)
    (fun j => rawOmega π t (I j) x)) ?_
  have hp : (∏ _j : Fin n, (s i x)^2) = (s i x)^(2 * n) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  exact congrArg (fun a : X.Os x =>
    a * h.cot.volume x (fun j => rawOmega π t (I j) x)) hp

end

end Bridge434.Jac
