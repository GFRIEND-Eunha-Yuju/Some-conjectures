import TestComponent52Window
import TestEtale50Analytic

/-! # Algebraize the extension while keeping the prescribed sheet

The comparison over T is fibrewise. No algebraicity of the map of
covering spaces is assumed: it follows by Riemann existence on T. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.TheoremSix.Isolated
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open Etale50.Analytic
variable {Y : Scheme.{0}} {T O A N : SchFT ℂ}

/-- The inverse of the second cartesian comparison embeds the actual
fibre product as the open. -/
theorem of_spreads (j : T ⟶ N) [IsOpenImmersion j.hom] {g : T ⟶ O} {τ : A ⟶ O}
    (h : Spreads j g τ) : HasExtension g τ j.hom := by
  obtain ⟨V,B,q,i,r,f,hf,he,s,t⟩ := h
  have : IsOpenImmersion i.hom := MorphismProperty.of_isPullback (P := @IsOpenImmersion) s.flip
    (by infer_instance)
  refine ⟨V.X,q.hom,hf,he,t.isoPullback.inv ≫ i.hom,inferInstance,?_⟩
  rw [Category.assoc,s.w,← Category.assoc,t.isoPullback_inv_fst]

/-- The base may be disconnected; the comparison must use the same `τ`
whose total space supplies the general type target. -/
theorem of_topological_extension {ρ : Y ⟶ Sp ℂ} [IsSFT ρ] [Smooth ρ]
    (g : T ⟶ O) (τ : A ⟶ O) [IsFinite τ.hom] [Etale τ.hom] (j : T.X ⟶ Y)
    [IsOpenImmersion j] (wj : j ≫ ρ = T.π)
    {E : Type} [TopologicalSpace E] (p : E → ρ.An (Sp.pt (RingHom.id ℂ))) (hp : FinCovering p)
    (h : {z : T.ratPt × E // j.an wj z.1 = p z.2} ≃ₜ
         {z : T.ratPt × A.ratPt // g.pt z.1 = τ.pt z.2})
    (hh : ∀ z, (h z).val.1 = z.val.1) : HasExtension g τ j := by
  let N : SchFT ℂ := ⟨Y,ρ⟩
  let v : T ⟶ N := ⟨j,wj⟩
  have : Smooth N.π := by change Smooth ρ; infer_instance
  have : IsOpenImmersion v.hom := by change IsOpenImmersion j; infer_instance
  obtain ⟨V,e,d,hf,he,hd⟩ := LocalSystem.smooth_finite_covering (O := N) p hp
  let a := Etale50.Analytic.restrict v p e d hd
  apply of_spreads v
  exact Spreads.of_analytic v g e τ (a.trans h) (fun z ↦ hh (a z))

#print axioms of_spreads
#print axioms of_topological_extension
end Positive.Whole.Component52
end
