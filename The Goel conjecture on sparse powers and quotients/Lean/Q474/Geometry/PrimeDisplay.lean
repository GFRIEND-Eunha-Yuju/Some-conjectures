import Q474.Geometry.PrimeOrbitGraph
import Q474.Geometry.StandardFiber
import Q474.Presentation

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta

namespace Q474.Geometry
open ProjectiveTest
noncomputable section
attribute [local instance] IsProjective.isProper

variable {K α : Type} [Field K] [NumberField K] [Fintype α]

theorem shape_of_embedding {X : SchFT K} (b : ProjectiveEmbedding X.π) :
    ∃ (s : Shape) (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom),
      shapeEmbedding f hf = b := by
  let f : X ⟶ target (quotientShape b) (base (Sp K)) :=
    ⟨prod.lift X.π b.j, by
      change _ ≫ prod.fst ≫ 𝟙 _ = _
      rw [prod.lift_fst_assoc, Category.comp_id]⟩
  refine ⟨_,f,b.closed,?_⟩
  cases b
  simp only [shapeEmbedding, f, quotientShape, prod.lift_snd, Equiv.symm_symm]

def displayData (g : α → K) (s : List (MvPolynomial (Bool × Option α) K))
    (X Y : SchFT K) (p : Y ⟶ X) (T : X.X.Opens) (b : ProjectiveEmbedding X.π)
    (J : Y.X.IdealSheafData) (k : Fin b.n) : Prop :=
  IsIntegral X.X ∧ IsIntegral Y.X ∧ Smooth Y.π ∧ IsProjective Y.π ∧
  HasNormalCrossings J ∧ (J.support : Set Y.X) = p.hom ⁻¹' (T : Set X.X)ᶜ ∧
  OAI.NumberTheory.Vojta.Geometry.Big (logCanonical Y.π J.support) ∧
  (∀ x, x ∈ T ↔ ∀ t, IsUnit (b.j.rawMap (PSpace.X (b.index t)) x)) ∧
  ∃ (j : Fin b.n) (w : Fin b.n → Option α → ℤ),
    Function.Injective (fun m : ℕ => (∏ l, g l ^ w j (some l)) ^ m) ∧
    ∀ (a : K) (u : EqPatch) (Q : Patch Y.π) (E : List Poly) (cut : Poly),
      u.Encodes a (b.patch k) → GraphEqs (b.patch k) Q p.hom a E →
      (Q.outside a cut : Set Y.X).Nonempty →
      ∃ d, torusGraphOpen s a u.2 E cut Q.n (fun l => torusWord K (w l)) d

set_option maxHeartbeats 2400000 in
theorem prime_display (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (s : List (MvPolynomial (Bool × Option α) K))
    (hn : nodeRadical (torusPresentation K (Option α)) s ≠ ⊥)
    (hp : (nodeRadical (torusPresentation K (Option α)) s).IsPrime) :
    (∃ d b, timeTest s d b) ∨
    ∃ (X Y : SchFT K) (p : Y ⟶ X) (T : X.X.Opens) (t : Shape)
      (f : X ⟶ target t (base (Sp K))) (hf : IsClosedImmersion f.hom)
      (J : Y.X.IdealSheafData) (k : Fin t.n),
      displayData g s X Y p T (shapeEmbedding f hf) J k := by
  rcases prime_orbit_graph g hg hind s hn hp with ht |
    ⟨U,V,π,q,T,b,k,j,w,hU,hπ,hr,hq,hbig,hT,_,hinj,hgraph⟩
  · exact Or.inl ht
  have := hr.integral
  have := hr.snc.smooth
  have hproj : IsProjective (q ≫ π) := IsProjective.comp q π
  have : IsSFT π := {}
  have : IsSFT (q ≫ π) := {}
  let X : SchFT K := ⟨U,π⟩
  let Y : SchFT K := ⟨V,q ≫ π⟩
  let p : Y ⟶ X := ⟨q,rfl⟩
  obtain ⟨nc,hs⟩ := snc_on_support (q ≫ π) _ hr.snc
  have hdata : displayData g s X Y p T b (vanishing (q ⁻¹' (T : Set U)ᶜ)) k := by
    refine ⟨hU,hr.integral,hr.snc.smooth,hproj,nc,hs,?_,hT,j,w,hinj,?_⟩
    · rw [hs]
      exact hbig
    · exact fun a u Q E cut => hgraph a u Q E cut rfl
  obtain ⟨t,f,hf,he⟩ := shape_of_embedding (X := X) b
  refine Or.inr ⟨X,Y,p,T,t,f,hf,vanishing (q ⁻¹' (T : Set U)ᶜ),?_⟩
  change ∃ l : Fin (shapeEmbedding f hf).n, displayData g s X Y p T (shapeEmbedding f hf) _ l
  rw [he]
  exact ⟨k,hdata⟩

end
end Q474.Geometry
