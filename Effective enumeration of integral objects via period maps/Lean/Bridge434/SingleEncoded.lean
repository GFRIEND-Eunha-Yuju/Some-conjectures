import OAI.NumberTheory.EffectiveVojta.SolverTheorems
import Mathlib

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

def singleInput (l : Coeff) (q : EqPatch) (k e : HeightCode) (c : ContactCode) : Input :=
  ((l, [(q, k, e, c)]), 1, (1, 1))

theorem singleInput_encoded (P : Solvers.Problem) (α : P.K) (a : Patch P.π)
    (l : Coeff) (q : EqPatch) (k e : HeightCode) (c : ContactCode)
    (ha : P.patches = [a]) (hb : P.b = 1) (hε : P.ε = 1)
    (hl : l.Represents α) (hq : q.Encodes α a)
    (hk : P.hKD.Realizes P.f a α k) (he : P.hA.Realizes P.f a α e)
    (hc : P.contact.Presented α a c) : P.Encoded α (singleInput l q k e c) := by
  refine ⟨hl, hb.symm, ?_, ?_⟩
  · rw [hε]
    change RatCode.val (1, 1) = 1
    simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
  · rw [ha]
    exact List.Forall₂.cons ⟨hq, hk, he, hc⟩ List.Forall₂.nil

#print axioms singleInput_encoded

end Q478.External
