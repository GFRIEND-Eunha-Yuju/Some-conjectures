import JacUnit
import JacReg
import JacGenerator

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.EffectiveVojta
open Filter Topology

namespace Bridge434.Jac

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {ι : Type*} {n m : ℕ}

/-- Enumerate the same ordered pairs on every chart. The local choice
of ratio coordinates may depend on the point. -/
theorem rawVolume_generates (h : SmoothN π n) (H : X.Line) (s : ι → X.Raw)
    (e : Fin m ≃ (Fin n → ι × ι))
    (charts : ∀ x : X, ∃ i : ι, ∃ t : ι → X.Raw, ∃ b : Fin n → ι,
      H.RegAt x (s i) ∧ IsUnit (s i x) ∧ t i x = 1 ∧ (∀ j, X.RegAt x (t j)) ∧
      (∀ᶠ y in 𝓝 x, ∀ j, s j y = s i y * t j y) ∧
      π.Chart x (fun j => t (b j) x)) :
    ((cotangent π).detLine * H ^ (2 * n)).Generates (fun j => rawVolume h s (e j)) := by
  constructor
  · intro j x
    obtain ⟨i, t, b, hi, _, _, ht, hs, _⟩ := charts x
    exact regAt_rawVolume_twist h H s t i (e j) x ht hi hs
  · intro x
    obtain ⟨i, t, b, _, hi, ht, _, hs, hz⟩ := charts x
    refine ⟨e.symm (fun j => (i, b j)), ?_⟩
    rw [e.apply_symm_apply]
    exact isUnit_rawVolume h s t i b x hi ht hs.self_of_nhds hz

end Bridge434.Jac
