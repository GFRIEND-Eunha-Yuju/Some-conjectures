import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace Bridge434.Jac

open cotangent KaehlerDifferential

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k} {n : ℕ}

/-- The chart fixes the proportionality unit for every tuple of differentials,
including linear combinations of exact forms. -/
theorem volume_det_chart (h : SmoothN π n) {x : X} {z : Fin n → X.Os x}
    (hz : π.Chart x z) :
    letI := (π.spOs x).toAlgebra
    ∃ (b : Module.Basis (Fin n) (X.Os x) Ω[X.Os x⁄k])
      (u : Ω[X.Os x⁄k] →ₗ[X.Os x] cotangent π x),
      (∀ i, b i = KaehlerDifferential.D k (X.Os x) (z i)) ∧
      (∀ a, u (KaehlerDifferential.D k (X.Os x) a) = dx π x a) ∧
      IsUnit (h.volume x z) ∧
      ∀ t : Fin n → Ω[X.Os x⁄k], h.cot.volume x (u ∘ t) = h.volume x z * b.det t := by
  letI := (π.spOs x).toAlgebra
  have chart := (Sp.chart_iff.mp hz).2
  rw [π.pt_ptOs_sp, Sp.toRingHom_pt] at chart
  change (algebraMap k (X.Os x)).FormalChart z at chart
  have constants (a : k) : dx π x (π.spOs x a) = 0 := by
    have ha := π.comp_spCoord (𝟙 _) a
    rw [Category.comp_id] at ha
    rw [π.spOs_apply, ha, π.rawMap_apply, dx_rel]
  obtain ⟨u, hu⟩ : ∃ u : Ω[X.Os x⁄k] →ₗ[X.Os x] cotangent π x,
      ∀ a, u (KaehlerDifferential.D k (X.Os x) a) = dx π x a :=
    Diff.exists_ofKaehler (B := X.Os x) (A := k) (E := (family π).diff.stalk x) constants
  refine ⟨chart.basis, u, chart.basis_apply, hu, h.volume_chart hz, ?_⟩
  let w := (h.cot.volume x).compLinearMap u
  have scale : w chart.basis = h.volume x z := by
    change h.cot.volume x (u ∘ chart.basis) = h.cot.volume x (dx π x ∘ z)
    apply congrArg (h.cot.volume x)
    funext i
    exact (congrArg u (chart.basis_apply i)).trans (hu (z i))
  intro t
  rw [← scale]
  exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det chart.basis w) t

end Bridge434.Jac
