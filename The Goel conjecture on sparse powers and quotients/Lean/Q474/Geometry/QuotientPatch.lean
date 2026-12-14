import Q474.Geometry.TorusWordGraph
import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.EffectiveVojta

namespace Q474.Geometry
noncomputable section

variable {α κ K : Type} [Field K] [Fintype α] [Fintype κ]
    {W X : Scheme.{0}} {π : X ⟶ Sp K} {φ : X ⟶ PSpace (Option κ)}
    {n : ℕ} {L : Submodule ℤ (α → ℤ)}

def quotientEmbedding (π : X ⟶ Sp K) (φ : X ⟶ PSpace (Option κ))
    (hc : IsClosedImmersion (Limits.prod.lift π φ)) (b : Fin n ≃ Option κ) :
    ProjectiveEmbedding π where
  ι := Option κ
  n := n
  index := b
  j := φ
  closed := hc

def quotientWeights (e : L ≃ₗ[ℤ] (κ → ℤ)) (b : Fin n ≃ Option κ) (j : Fin n) : α → ℤ :=
  (b j).elim 0 (fun k => (e.symm (Pi.basisFun ℤ κ k)).val)

theorem quotientPatch_coordinates (q : W ⟶ X) (f : α → W.Rawˣ)
    (e : L ≃ₗ[ℤ] (κ → ℤ)) (b : Fin n ≃ Option κ)
    (hc : IsClosedImmersion (Limits.prod.lift π φ))
    (hφ : PSpace.HasCoords (q ≫ φ) (fun i => i.elim 1 (fun k => (quotientUnits e f k).val)))
    {A : Type} [CommRing A] [IsLocalRing A] (z : W.pt A) :
    let P := (quotientEmbedding π φ hc b).patch (b.symm none)
    (q.pt z).support ∈ P.U ∧ P.ev (q.pt z) =
      fun j => z.eval (sectionCharacter f (quotientWeights e b j)).val := by
  let a := fun i : Option κ => i.elim (1 : W.Raw) (fun k => (quotientUnits e f k).val)
  have hr := hφ.rep z
  rw [Scheme.pt.pt_comp] at hr
  have hv : (fun j => z.eval (sectionCharacter f (quotientWeights e b j)).val) =
      (fun i => z.eval (a i)) ∘ b := by
    funext j
    rw [Function.comp_apply, quotientWeights]
    cases b j with
    | none => simp [sectionCharacter, a]
    | some k => rfl
  rw [hv]
  apply ProjectiveEmbedding.patch_iff.mpr
  refine ⟨ProjectiveEmbedding.rep_comp (e := quotientEmbedding π φ hc b) hr, ?_⟩
  rw [Function.comp_apply, b.apply_symm_apply]
  exact map_one _

theorem quotientPatch_range (q : W ⟶ X) (f : α → W.Rawˣ)
    (e : L ≃ₗ[ℤ] (κ → ℤ)) (b : Fin n ≃ Option κ)
    (hc : IsClosedImmersion (Limits.prod.lift π φ))
    (hφ : PSpace.HasCoords (q ≫ φ) (fun i => i.elim 1 (fun k => (quotientUnits e f k).val))) :
    Set.range q ⊆ ((quotientEmbedding π φ hc b).patch (b.symm none)).U := by
  rintro _ ⟨w, rfl⟩
  have h := (quotientPatch_coordinates q f e b hc hφ (W.ptOs w)).1
  rwa [Scheme.pt.support_pt, Scheme.pt.support_ptOs] at h

end
end Q474.Geometry
