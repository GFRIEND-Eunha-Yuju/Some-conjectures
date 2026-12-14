import Q474.Counter.SupportHeight
import Q474.Geometry.StandardRefinement

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta Q474.Geometry
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
variable {K α : Type} [Field K] [Fintype α] {k n : ℕ} {U Y : SchFT K}

set_option maxHeartbeats 2500000 in
theorem support_columns_complete (e : (Bool × Option α) ≃ Fin k)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ))
    (κ : Fin n → Type) (a : ∀ i, κ i ≃ ↥(p i).coeff.support)
    (Φ : ∀ i, Y.X ⟶ PSpace (κ i)) (t : U ⟶ (orbitAP K e).obj) (j : U ⟶ Y)
    {s : Shape} (g : Y ⟶ target s (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (o : Fin s.n) (f : U ⟶ (standardAP K s o).obj)
    (eq : j ≫ g = f ≫ standardMap K s o)
    {b c d h l : ℕ} (r : Fin b → MvPolynomial (Fin s.n) K)
    (u : Fin c → MvPolynomial (Fin s.n) K) (v : Fin d → MvPolynomial (Fin s.n) K)
    (w : Fin h → MvPolynomial (Fin s.n) K)
    (hc : ∀ (F : Type) [Field F] (x : U.X.pt F) (i : Fin n), ∃ z : F, z ≠ 0 ∧
      ∀ m, z * (j.hom.pt x).eval ((Φ i).rawMap (PSpace.X m)) =
        ((t.hom ≫ (orbitIso K e).hom).pt x).toRingHom (single (a i m).val 1))
    (ht : ∀ (F : Type) [Field F] [Algebra K F] (y : Y.X.pt F),
      Y.π.pt y = Sp.pt (algebraMap K F) → y.support ∈ ((shapeEmbedding g hg).patch o).U →
      ∀ T : ∀ i, κ i → F, (∀ i, ∃ z : F, z ≠ 0 ∧
        ∀ m, z * y.eval ((Φ i).rawMap (PSpace.X m)) = T i m) →
      columnTest l
        (fun i => (r i).eval₂ (algebraMap K F) (((shapeEmbedding g hg).patch o).ev y))
        (fun i => (u i).eval₂ (algebraMap K F) (((shapeEmbedding g hg).patch o).ev y))
        (fun i => (v i).eval₂ (algebraMap K F) (((shapeEmbedding g hg).patch o).ev y))
        (fun i => (w i).eval₂ (algebraMap K F) (((shapeEmbedding g hg).patch o).ev y)) T) :
    columnAC (orbitAP K e) (standardAP K s o) t f l r u v w (supportColumns e p) := by
  intro F _ _ ρ x
  letI := ρ.toAlgebra
  have he := standard_refinement_eval j g hg o (𝟙 U) f (by rw [Category.id_comp,eq]) x.1
  simp only [id_hom,Scheme.pt.pt_id] at he
  have hh := ht F (j.hom.pt x.1) (by rw [j.pt_over]; exact x.2) he.1 _ (hc F x.1)
  rw [he.2] at hh
  obtain ⟨z,hz,hz'⟩ := hh
  refine ⟨z,hz,fun i b m => ?_⟩
  obtain ⟨i',b',h'⟩ := hz' i b (fun h => (a h).symm (m h))
  refine ⟨i',b',?_⟩
  have hb : (orbitAP K e).obj.π.pt (t.hom.pt x.1) = Sp.pt ρ := by rw [t.pt_over,x.2]
  simp only [pt_val,supportColumns_eval e p ρ _ hb]
  simp only [Equiv.apply_symm_apply,Scheme.pt.pt_comp] at h'
  exact h'

end
end Q474.Counter
