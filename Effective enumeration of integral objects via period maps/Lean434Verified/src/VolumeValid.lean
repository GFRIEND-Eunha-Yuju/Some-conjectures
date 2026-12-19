import VolumeGeometric
import VolumeInputEff
import VolumeCode
import VolumeMinor

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry Bridge434.Jac MvPolynomial

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3600000

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

/-- The equations used for the Jacobian may be a separate generating set for
the radical ideal of the selected patch. -/
def FullJacobian (Ω : Type) [Field Ω] [Algebra k Ω] (e : ProjectiveEmbedding π)
    (α : k) (c : Coeff) (eqs : EqProjective) (n : ℕ) (ps : List Poly) : Prop :=
  n ≤ e.n ∧ ∀ i : Fin e.n, patchIndex c eqs = i.val →
    ∀ x : X.pt Ω, π.pt x = Sp.pt (algebraMap k Ω) → x.support ∈ (e.patch i).U →
    (∀ p ∈ ps, aeval ((e.patch i).ev x) (p.val α e.n) = 0) ∧
    ∃ b : Fin (e.n-n) → Poly, (∀ j, b j ∈ ps) ∧
      ∃ a : Fin (e.n-n) → Fin e.n,
        aeval ((e.patch i).ev x) (minorPoly (fun j => (b j).val α e.n) id a) ≠ 0

theorem jacInput_valid [AlgebraicGeometry.IsReduced X] {n : ℕ}
    (h : SmoothN π n) (e : ProjectiveEmbedding π) (α : k)
    (c : Coeff) (eqs : EqProjective) (ps : List Poly) (hd : eqs.1 = e.n)
    (hgeo : FullJacobian Ω e α c eqs n ps) :
    VolumeInput.Valid (jacInput (c, eqs, n, ps)) α e := by
  let r := e.n - n
  have hr : r+n = e.n := Nat.sub_add_cancel hgeo.1
  let ρ := volumeIndex hr
  obtain ⟨blocks, hb, hm⟩ := relationRows_spec ps r
  obtain ⟨m, order, ho⟩ := orderedPairs_spec e.n n
  let ord := order.trans (Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.prodCongr ρ.symm ρ.symm))
  let q := fun (b : Fin r → Poly) (j : Fin m) =>
    jacCode e.n (List.ofFn b) (List.ofFn fun l => ((order j l).1.val, (order j l).2.val))
  let g := fun (b : Fin r → Poly) (a : Fin r) => rename ρ.symm ((b a).val α e.n)
  have hrows : jacBlocks eqs.1 n ps = (blocks.map q).map List.ofFn := by
    rw [hd, jacBlocks, hb, ho, List.map_map, List.map_map]
    apply congrArg (fun f => blocks.map f)
    funext b
    simp only [Function.comp_apply, List.map_ofFn]
    rfl
  change VolumeInput.Valid (c, eqs, 2*n, jacBlocks eqs.1 n ps) α e
  rw [hrows]
  refine valid_of_geometric_blocks (Ω := Ω) h e α c eqs ρ ord blocks q g ?_ ?_
  · intro b _ j
    exact jacCode_val α hr b (order j)
  · intro i hi x hx hu
    obtain ⟨hz, b, hmem, a, ha⟩ := hgeo.2 i hi x hx hu
    constructor
    · intro l hl j
      have ht := hz (l j) ((hm l).mp hl j)
      let xy : Fin e.n → Ω := fun a => x.eval (e.ratio i a)
      change aeval (xy ∘ ρ) (rename ρ.symm ((l j).val α e.n)) = 0
      rw [aeval_rename, Function.comp_assoc, ρ.self_comp_symm, Function.comp_id]
      exact ht
    · refine ⟨b, (hm b).mpr hmem, ρ.symm ∘ a, ?_⟩
      exact (minor_rename_equiv ρ (fun j => (b j).val α e.n) a
        ((e.patch i).ev x)).trans_ne ha

#print axioms jacInput_valid

end Q478.External
