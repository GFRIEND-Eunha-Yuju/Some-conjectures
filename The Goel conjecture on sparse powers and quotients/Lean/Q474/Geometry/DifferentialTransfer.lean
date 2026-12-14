import Q474.Geometry.DifferentialClear
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
theorem differential_row_map {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] {n : ℕ} (e : F →ₐ[K] E)
    (f : Fin n → F) (z d : F) (u : Fin n → F)
    (h : d • KaehlerDifferential.D K F z = ∑ i, u i • dlog K (f i)) :
    e d • KaehlerDifferential.D K E (e z) =
      ∑ i, e (u i) • dlog K (e (f i)) := by
  letI := e.toRingHom.toAlgebra
  letI : IsScalarTower K F E :=
    IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  have hsm (c : F) (v : Ω[E⁄K]) : c • v = e c • v :=
    (IsScalarTower.algebraMap_smul E c v).symm
  have hD (x : F) : KaehlerDifferential.map K K F E (KaehlerDifferential.D K F x) =
      KaehlerDifferential.D K E (e x) :=
    KaehlerDifferential.map_D K K F E x
  have ht := congrArg (KaehlerDifferential.map K K F E) h
  simpa only [dlog, map_sum, map_smul, hD, hsm, map_inv₀] using ht


theorem differential_row_equiv {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] {n : ℕ} (e : F ≃ₐ[K] E)
    (f : Fin n → F) (z d : F) (u : Fin n → F) :
    d • KaehlerDifferential.D K F z = ∑ i, u i • dlog K (f i) ↔
    e d • KaehlerDifferential.D K E (e z) = ∑ i, e (u i) • dlog K (e (f i)) := by
  refine ⟨differential_row_map e.toAlgHom f z d u,fun h => ?_⟩
  simpa using differential_row_map e.symm.toAlgHom (fun i => e (f i)) (e z) (e d)
    (fun i => e (u i)) h

end Q474.Geometry
