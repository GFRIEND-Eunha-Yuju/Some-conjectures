import Mathlib
import Q476.GrowthCoordinate

/-! Northcott finiteness in projective space over a fixed number field. -/

namespace Q476.Growth

/-- Scale a representative at one nonzero coordinate. The other coordinates
    then have scalar heights bounded by the projective height. -/
theorem projective_northcott {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    (t : ℝ) : {p : Projectivization K (ι → K) | p.logHeight ≤ t}.Finite := by
  have tuples : {x : ι → K | ∀ i, Height.logHeight₁ (x i) ≤ t}.Finite :=
    Set.Finite.pi' (κ := fun _ : ι => K)
      (t := fun _ => {a : K | Height.logHeight₁ a ≤ t})
      (fun _ => NumberField.finite_setOfPred_logHeight₁_le K t)
  have representatives :
      {x : {v : ι → K // v ≠ 0} | ∀ i, Height.logHeight₁ (x.val i) ≤ t}.Finite :=
    tuples.preimage (f := fun x : {v : ι → K // v ≠ 0} => x.val)
      Subtype.val_injective.injOn
  apply (representatives.image (Projectivization.mk' K)).subset
  intro p hp
  obtain ⟨j, hj⟩ : ∃ j : ι, p.rep j ≠ 0 := by
    by_contra! h
    exact p.rep_ne_zero (funext h)
  let x := (p.rep j)⁻¹ • p.rep
  have one : x j = 1 := by
    change (p.rep j)⁻¹ * p.rep j = 1
    exact inv_mul_cancel₀ hj
  have nonzero : x ≠ 0 := smul_ne_zero (inv_ne_zero hj) p.rep_ne_zero
  have represents : Projectivization.mk K x nonzero = p :=
    ((Projectivization.mk_eq_mk_iff' K x p.rep nonzero p.rep_ne_zero).mpr
      ⟨(p.rep j)⁻¹, rfl⟩).trans p.mk_rep
  refine ⟨⟨x, nonzero⟩, ?_, represents⟩
  intro i
  apply (coordinate_height_le one i).trans
  rw [← Projectivization.logHeight_mk nonzero, represents]
  exact hp

end Q476.Growth
