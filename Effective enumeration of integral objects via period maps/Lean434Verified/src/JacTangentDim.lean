import JacSchemeChart

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry

namespace Bridge434.Jac

variable {X : Scheme.{0}} {K F : Type} [Field K] [Field F]
  {π : X ⟶ Sp K} {n : ℕ}

theorem patch_tangent_equiv (P : Patch π) (h : SmoothN π n)
    {y : X.pt F} (hy : y.support ∈ P.U) :
    Nonempty (π.Tangent y ≃ₗ[F] (Fin n → F)) := by
  obtain ⟨b, hb⟩ := exists_scheme_chart h P hy
  exact ⟨LinearEquiv.ofBijective (π.tangentEval y (fun j => P.z (b j) y.support))
    (Scheme.Hom.Chart.bijective_tangentEval hb)⟩

theorem patch_tangent_finrank (P : Patch π) (h : SmoothN π n)
    {y : X.pt F} (hy : y.support ∈ P.U) :
    Module.finrank F (π.Tangent y) = n := by
  obtain ⟨e⟩ := patch_tangent_equiv P h hy
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem patch_tangentEval_raw (P : Patch π) (y : X.pt F) (v : π.Tangent y) :
    π.tangentEval y (fun i => P.z i y.support) v = fun i => v.raw (P.z i) :=
  rfl

end Bridge434.Jac
