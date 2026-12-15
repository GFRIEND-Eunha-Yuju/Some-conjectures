import VolumeJacobian
import VolumeDet
import JacGeometric

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence Bridge434.Jac
open MvPolynomial

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3600000

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X] {π : X ⟶ Sp k}
    {β r : Type} [Fintype r] [DecidableEq r] {n m : ℕ}

theorem valid_of_geometric_blocks (h : SmoothN π n) (e : ProjectiveEmbedding π)
    (α : k) (c : Coeff) (eqs : EqProjective)
    (ρ : r ⊕ Fin n ≃ Fin e.n)
    (ord : Fin m ≃ (Fin n → (r ⊕ Fin n) × (r ⊕ Fin n)))
    (blocks : List β) (q : β → Fin m → Poly)
    (g : β → r → MvPolynomial (r ⊕ Fin n) k)
    (hq : ∀ l ∈ blocks, ∀ j, (q l j).val α e.n = rename ρ (jacDet (g l) (ord j)))
    (he : ∀ i : Fin e.n, patchIndex c eqs = i.val →
      ∀ x : X.pt Ω, π.pt x = Sp.pt (algebraMap k Ω) → x.support ∈ (e.patch i).U →
      (∀ l ∈ blocks, ∀ a, aeval ((e.patch i).ev x ∘ ρ) (g l a) = 0) ∧
      (∃ l ∈ blocks, ∃ a : r → r ⊕ Fin n,
        aeval ((e.patch i).ev x ∘ ρ) (minorPoly (g l) id a) ≠ 0)) :
    VolumeInput.Valid (c, eqs, 2*n, (blocks.map q).map List.ofFn) α e := by
  apply valid_of_jacobian_blocks h e α c eqs ρ ord blocks q g
  intro i hi F _ _ y hy hu
  letI := (π.spOs y.support).toAlgebra
  obtain ⟨hg, hm⟩ := geometric_relations (Ω := Ω) (e.patch i) ρ blocks g (he i hi) y hy hu
  refine ⟨hg, hm, ?_⟩
  intro l hl j
  change (q l j).eval _ (List.ofFn ((e.patch i).ev y)) = _
  rw [Poly.eval_ofFn]
  let xy : Fin e.n → F := fun a => y.eval (e.ratio i a)
  change aeval xy ((q l j).val α e.n) = _
  rw [hq l hl j, aeval_rename, jacDet_eval]
  apply congrArg Matrix.det
  ext a b
  cases a with
  | inl a =>
    exact (evalOs_aeval y hy (fun u => e.ratio i (ρ u) y.support)
      (pderiv b (g l a))).symm
  | inr a => rfl

#print axioms valid_of_geometric_blocks

end Q478.External
