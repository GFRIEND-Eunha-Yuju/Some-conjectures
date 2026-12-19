import TestComponent53NormalBasis
import TestComponent52RET

/-! # The return cover over the normal support of the given window
The comparison is over the original window, not an unspecified isomorphism
of total spaces.  The second result only needs an algebraic realization
of this particular cover. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.TheoremSix.Isolated
open Q478.Res Q478.Res.Glue Q478.Cover Etale50.Analytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ} [IsSFT ρ] [IsQuasiProjective ρ]
  {T O A : SchFT ℂ} [Smooth T.π]

theorem normal_cover (hn : nnNormal Y) (g : T ⟶ O) (τ : A ⟶ O)
    [IsFinite τ.hom] [Etale τ.hom] (j : T.X ⟶ Y) [IsOpenImmersion j]
    [IsDominant j] (wj : j ≫ ρ = T.π) (hr : Returns g τ j wj) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → ρ.An s₀), FinCovering p ∧
      ∃ h : {z : T.ratPt × E // j.an wj z.1 = p z.2} ≃ₜ
        {z : T.ratPt × A.ratPt // g.pt z.1 = τ.pt z.2}, ∀ z, (h z).val.1 = z.val.1 :=
  Normal52.Return.comparison g τ j wj (normal_basis hn j wj) hr

/-- Keep the comparison for the actual `τ` when passing to the algebraic model. -/
theorem normal_cover_problem (hn : nnNormal Y) (g : T ⟶ O) (τ : A ⟶ O)
    [IsFinite τ.hom] [Etale τ.hom] (j : T.X ⟶ Y) [IsOpenImmersion j]
    [IsDominant j] (wj : j ≫ ρ = T.π) (hr : Returns g τ j wj) :
    let N : SchFT ℂ := ⟨Y,ρ⟩
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → N.ratPt), FinCovering p ∧
      (∀ (V : SchFT ℂ) (e : V ⟶ N) (_ : IsFinite e.hom) (_ : Etale e.hom)
        (d : E ≃ₜ V.ratPt), (∀ z, e.pt (d z) = p z) → HasExtension g τ j) := by
  intro N
  obtain ⟨E,t,p,hp,h,hh⟩ := normal_cover hn g τ j wj hr
  refine ⟨E,t,p,hp,?_⟩
  intro V e hf he d hd
  let v : T ⟶ N := ⟨j,wj⟩
  have : IsOpenImmersion v.hom := by change IsOpenImmersion j; infer_instance
  let a := Etale50.Analytic.restrict v p e d hd
  apply of_spreads v
  exact Spreads.of_analytic v g e τ (a.trans h) (fun z ↦ hh (a z))

#print axioms normal_cover
#print axioms normal_cover_problem
end Positive.Whole.Component52
end
