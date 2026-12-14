import Q473.CountBridge.GeomFibers

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

namespace Q473.CountBridge

universe u

/-- An étale algebra over a domain embeds in its reduced generic fibre. -/
theorem reduced_etale_domain (R A : Type u) [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Algebra.Etale R A] : _root_.IsReduced A := by
  let f := Algebra.TensorProduct.includeRight (R := R) (A := FractionRing R) (B := A)
  have : _root_.IsReduced (FractionRing R ⊗[R] A) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing R) _
  apply isReduced_of_injective f
  have he : ⇑f = (LinearMap.rTensor A (Algebra.ofId R (FractionRing R)).toLinearMap).comp
      (Algebra.TensorProduct.lid R A).symm.toLinearMap := by
    ext a
    simp [f]
  rw [he]
  exact (Module.Flat.rTensor_preserves_injective_linearMap
    (Algebra.ofId R (FractionRing R)).toLinearMap (IsFractionRing.injective R (FractionRing R))).comp
      (Algebra.TensorProduct.lid R A).symm.injective

private theorem reduced_chart {R A : Type u} [CommRing R] [CommRing A]
    {f : R →+* A} (h : f.IsStandardSmooth) (hR : IsField R) : _root_.IsReduced A := by
  let := hR.toField
  obtain ⟨r, g, _, hg⟩ := h.exists_etale_mvPolynomial
  let := g.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin r) R) A := hg.toAlgebra
  exact reduced_etale_domain (MvPolynomial (Fin r) R) A

/-- Smoothness over a field gives reducedness on a neighbourhood of every
point, hence on the entire scheme. -/
theorem reduced_smooth_over_field {X B : Scheme.{u}} (x : X ⟶ B)
    [Smooth x] [IsIntegral B] [Subsingleton B] : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro z
  obtain ⟨U, _, V, hV, hz, e, hs⟩ := Smooth.exists_isStandardSmooth x z
  have hU : U = ⊤ := by
    apply top_unique
    intro b _
    rw [Subsingleton.elim b (x z)]
    exact e hz
  subst U
  have : _root_.IsReduced Γ(X, V) :=
    reduced_chart hs (isField_of_isIntegral_of_subsingleton B)
  let : Algebra Γ(X, V) (X.presheaf.stalk z) := (X.presheaf.germ V z hz).hom.toAlgebra
  have := hV.isLocalization_stalk ⟨z, hz⟩
  exact isReduced_localizationPreserves (hV.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
    (X.presheaf.stalk z) inferInstance

theorem integral_smooth_over_field {X B : Scheme.{u}} (x : X ⟶ B)
    [Smooth x] [GeometricallyIrreducible x] [IsIntegral B] [Subsingleton B] :
    IsIntegral X := by
  have : IrreducibleSpace X := GeometricallyIrreducible.irreducibleSpace x x.isOpenMap
  have := reduced_smooth_over_field x
  exact isIntegral_of_irreducibleSpace_of_isReduced X

end Q473.CountBridge
