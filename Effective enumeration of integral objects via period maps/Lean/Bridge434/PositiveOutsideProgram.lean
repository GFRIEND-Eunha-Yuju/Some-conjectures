import PositiveExcluded
import EquationInput
import JacSmooth

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3200000

open OAI.NumberTheory.Transcendence
open Positive

def AdmissibleTarget (M : IntermediateField ℚ ℂ) [NumberField M] (α : M)
    (c : Coeff) (q : EqProjective) (r : ℕ) : Prop :=
  ∃ (X : Scheme.{0}) (π : X ⟶ sp M) (_ : IsProper π) (_ : Smooth π) (_ : IsIntegral X)
    (H : X.Line) (_ : H.IsAmple) (m : ℕ) (_ : 0 < m)
    (s : Γ(Geometry.Bridge.sheaf (Geometry.canonical π ^ m / H), ⊤)) (_ : s ≠ 0)
    (e : ProjectiveEmbedding π), e.n = r ∧ c.Represents α ∧ q.Encodes α e ∧
      0 < topologicalKrullDim X

theorem outside_program :
    ∃ g : Coeff × EqProjective →. Poly, Partrec g ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M] (α : M)
        (c : Coeff) (q : EqProjective) (r : ℕ), AdmissibleTarget M α c q r →
        ∃ p ∈ g (c,q), ∀ y : Fin r → qbar,
          Outside (IntermediateField.inclusion (nf_le_qbar M) α) q p y →
          ¬ ∀ i, (y i : ℂ) ∈ M := by
  obtain ⟨g,hg,h⟩ := equation_cut_vectors
  refine ⟨g,hg,?_⟩
  rintro M _ α c q r ⟨X,π,hp,hs,hi,H,ha,m,hm,s,hn,e,rfl,hc,hq,hd⟩
  obtain ⟨p,hp',_,_,_,_,_,_,hv⟩ := h M X π H ha m hm s hn e α c q hc hq hd
  exact ⟨p,hp',outside_excludes M α q p hv⟩

#print axioms outside_program
end Q478.External
