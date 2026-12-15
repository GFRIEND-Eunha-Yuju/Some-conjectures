import JacPatchChart
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume
import Mathlib.AlgebraicGeometry.ResidueField

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry

namespace Bridge434.Jac

theorem exists_scheme_chart {X : Scheme.{0}} {K : Type} [Field K]
    {π : X ⟶ Sp K} {n : ℕ} (h : SmoothN π n) (P : Patch π)
    {x : X} (hx : x ∈ P.U) :
    ∃ b : Fin n → Fin P.n, π.Chart x (fun j => P.z (b j) x) := by
  let y : X.pt (X.residueField x) := ⟨X.fromSpecResidueField x⟩
  have hy : y.support = x :=
    X.fromSpecResidueField_apply x (IsLocalRing.closedPoint (X.residueField x))
  have := h.smooth
  have hc := exists_patch_chart P (x := y) (by rwa [hy]) (π.smoothAt y.support)
  rw [hy, h.rdim x] at hc
  exact hc

end Bridge434.Jac
