import Q474.Counter.SupportComplete
import Q474.Counter.OrbitErrorHeight
import Q474.Geometry.AtlasHeightCodes

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta Q474.Geometry
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {k n h : ℕ} {U Y : SchFT K}
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))

set_option maxHeartbeats 4000000 in
theorem columns_lift (r : (Bool × Option α) ≃ Fin k) (t : U ⟶ (orbitAP K r).obj)
    (j : U ⟶ Y) (b : Option (Option α) ≃ Fin h)
    (e : T ⟶ (target (orbitShape b) (base (Sp K))).X)
    (he : PSpace.HasCoords (e ≫ prod.snd) (fun i : Option (Option α) =>
      i.elim 1 (fun z => (stratumUnits (𝟙 T) z).val)))
    (q : Y ⟶ target (orbitShape b) (base (Sp K)))
    (hc : j.hom ≫ q.hom = (t.hom ≫ (orbitIso K r).hom) ≫ e)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (hp : ∀ i, p i ≠ 0)
    {s : Shape} (g : Y ⟶ target s (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (o : Fin s.n) (f : U ⟶ (standardAP K s o).obj)
    (eq : j ≫ g = f ≫ standardMap K s o)
    {a₁ a₂ a₃ a₄ l : ℕ} (R : Fin a₁ → MvPolynomial (Fin s.n) K)
    (S : Fin a₂ → MvPolynomial (Fin s.n) K) (V : Fin a₃ → MvPolynomial (Fin s.n) K)
    (W : Fin a₄ → MvPolynomial (Fin s.n) K)
    (test : columnAC (orbitAP K r) (standardAP K s o) t f l R S V W (supportColumns r p))
    (a : K) (I J : Y.X.IdealSheafData)
    (H₁ : Presentation (FixedRank.logCanonicalBundle Y.π I))
    (H₂ : Presentation (FixedRank.logCanonicalBundle Y.π J))
    {A : Y.X.Modules} (G : Presentation A)
    (hG : ∀ (F : Type) [Field F] [NumberField F] (y : Y.X.pt F),
      G.height y = projectiveHeight (fun i => y.eval ((coordMap q).rawMap (PSpace.X i))))
    (h1 : ∀ y : Y.X.pt K, Y.π.pt y = Sp.pt (RingHom.id K) →
      y.support ∈ ((shapeEmbedding g hg).patch o).U →
      (fun i => (R i).eval (((shapeEmbedding g hg).patch o).ev y)) ≠ 0 ∧
      (fun i => (S i).eval (((shapeEmbedding g hg).patch o).ev y)) ≠ 0 ∧
      H₁.height y = projectiveHeight (fun i => (R i).eval (((shapeEmbedding g hg).patch o).ev y)) -
        projectiveHeight (fun i => (S i).eval (((shapeEmbedding g hg).patch o).ev y)))
    (h2 : ∀ y : Y.X.pt K, Y.π.pt y = Sp.pt (RingHom.id K) →
      y.support ∈ ((shapeEmbedding g hg).patch o).U →
      (fun i => (V i).eval (((shapeEmbedding g hg).patch o).ev y)) ≠ 0 ∧
      (fun i => (W i).eval (((shapeEmbedding g hg).patch o).ev y)) ≠ 0 ∧
      H₂.height y = projectiveHeight (fun i => (V i).eval (((shapeEmbedding g hg).patch o).ev y)) -
        projectiveHeight (fun i => (W i).eval (((shapeEmbedding g hg).patch o).ev y)))
    (v : Poly × Poly × ℕ) (w : α → K) (hw : ∀ i, w i ≠ 0) (B B' : ℕ)
    (ho : OpenOrbit r t j ⊤ ((shapeEmbedding g hg).patch o) a v w hw B) (hle : B ≤ B') :
    liftedContactTail w hw p e q I J H₁ H₂ G ((shapeEmbedding g hg).patch o) a l B' v := by
  apply OpenOrbit.to_lifted r t j ⊤ _ a v w hw B B' ho hle p e q hc I J H₁ H₂ G l
  intro m hm x hx _ _ _ _
  refine ⟨?_,lifted_error_height r t j b e he q hc G hG _ x hx⟩
  have hz := (stratum_orbit_values (t.hom ≫ (orbitIso K r).hom) w hw m hm x hx).1
  rw [Category.assoc,orbitIso_over,Scheme.pt.pt_comp,t.pt_over] at hz
  have hy := (j.pt_over x).trans hz
  have h := standard_refinement_eval j g hg o (𝟙 U) f (by rw [Category.id_comp,eq]) x
  simp only [id_hom,Scheme.pt.pt_id] at h
  obtain ⟨hr,hs,h₁⟩ := h1 _ hy h.1
  obtain ⟨hv,hw',h₂⟩ := h2 _ hy h.1
  rw [h.2] at hr hs hv hw' h₁ h₂
  rw [h₁,h₂,← hx]
  exact support_column_height r p hp _ t f R S V W test x hz hr hs hv hw'

end
end Q474.Counter
