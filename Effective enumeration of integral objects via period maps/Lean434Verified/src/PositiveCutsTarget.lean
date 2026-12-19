import PositiveApplyOutside
import PositiveVectorCut
import EquationInput
import JacSmooth

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3200000

open Positive
open OAI.NumberTheory.Transcendence

def CutsTarget (g : Coeff × EqProjective →. Poly) : Prop :=
      ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ sp K)
        [IsProper π] [Smooth π] [IsIntegral X],
      ∀ (H : X.Line), H.IsAmple → ∀ (m : ℕ), 0 < m →
      ∀ s : Γ(Geometry.Bridge.sheaf (Geometry.canonical π ^ m / H), ⊤), s ≠ 0 →
      ∀ (e : ProjectiveEmbedding π) (α : K) (c : Coeff) (q : EqProjective),
      c.Represents α → q.Encodes α e → 0 < topologicalKrullDim X →
        ∃ p ∈ g (c,q), (∃ D : ℕ, ∀ t ∈ p, t.1.length = D) ∧
        ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        (∀ y : sp K ⟶ X, y ≫ π = 𝟙 _ →
          supp (spMap (algebraMap K (AlgebraicClosure K)) ≫ y) ∈ Z) ∧
        (∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F),
          e.HasCoordinates x u →
          (x.support ∈ Z ↔ p.eval ((π.pt x).toRingHom α) (List.ofFn u) = 0)) ∧
        ∀ {F : Type} [Field F] [Algebra K F] (u : Fin e.n → F),
          (∀ i, u i ∈ Set.range (algebraMap K F)) →
          ∀ i, u i = 1 → (∀ r ∈ q.2, r.eval (algebraMap K F α) (List.ofFn u) = 0) →
          p.eval (algebraMap K F α) (List.ofFn u) = 0
theorem cuts_exclude {g : Coeff × EqProjective →. Poly} (h : CutsTarget g) :
    Excludes g := by
  rintro M _ α c q r ⟨X,π,hp,hs,hi,H,ha,m,hm,s,hn,e,rfl,hc,hq,hd⟩
  obtain ⟨p,hp',_,_,_,_,_,_,hv⟩ := h M X π H ha m hm s hn e α c q hc hq hd
  exact ⟨p,hp',outside_excludes M α q p hv⟩

theorem exists_cuts_target :
    ∃ g, Partrec g ∧ CutsTarget g ∧ Excludes g := by
  obtain ⟨g,hg,h⟩ := equation_cut_vectors
  exact ⟨g,hg,h,cuts_exclude h⟩

#print axioms exists_cuts_target
end Q478.External
