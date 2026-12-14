import Q474.Geometry.AmbientIdeal

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData ambientIdeal_data

@[local effect] theorem homogeneous_semi :
    Can (EFIELD K, INPUT (n : ℕ) (p : MvPolynomial (Fin n) K) (d : ℕ),
      semi (p.IsHomogeneous d)) := by
  eff_intro' K n p d
  eff_semi_via ∀ v ∈ p.support, v.degree = d
  · eff
  · simp only [MvPolynomial.IsHomogeneous, MvPolynomial.IsWeightedHomogeneous,
      MvPolynomial.mem_support_iff, Finsupp.degree_eq_weight_one]
    exact ⟨fun h _ hv => h _ hv, fun h _ hv => h hv⟩

def realizesIdeal {K : Type} [Field K] (s : Shape)
    (I : (target s (base (Sp K))).X.IdealSheafData) (B : List (MvPolynomial (Fin s.n) K)) :=
  ∃ h, ambientIdeal s B h = I

@[local effect] theorem realizesIdeal_semi :
    Can (EFIELD K, INPUT (s : Shape)
      (I : (target s (base (Sp K))).X.IdealSheafData) (B : List (MvPolynomial (Fin s.n) K)),
      semi (realizesIdeal s I B)) := by
  eff_intro' K s I B
  eff_semi_via ∃ h : ∀ p ∈ B, ∃ d, p.IsHomogeneous d,
    ambientIdeal s B h ≤ I ∧ I ≤ ambientIdeal s B h
  · eff
  · simp only [realizesIdeal, le_antisymm_iff]

theorem ideal_has_equations {K : Type} [Field K] (s : Shape)
    (I : (target s (base (Sp K))).X.IdealSheafData) :
    ∃ B, realizesIdeal s I B := by
  let e := shapeEmbedding (𝟙 (target s (base (Sp K)))) (by
    change IsClosedImmersion (𝟙 _)
    infer_instance)
  have hc : IsClosedImmersion I.subschemeι := by infer_instance
  obtain ⟨B,h,hB⟩ := @ProjectiveEmbedding.exists_equations K _ _ _ e _ I.subschemeι hc
  exact ⟨B,h,hB.trans I.ker_subschemeι⟩

theorem equations_search :
    Can (EFIELD K, INPUT (s : Shape)
      (I : (target s (base (Sp K))).X.IdealSheafData),
      FIND B, realizesIdeal s I B) := by
  eff_intro' K s I
  eff_search
  · exact ideal_has_equations s I
  · eff
  · eff

end
end Q474.Geometry
