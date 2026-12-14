import Mathlib

/-!
Torsion in multiplicative notation suffices for every additive fibre.
The point translating a nonempty fibre is used only in a finiteness proof.
-/
namespace Q472.Abelian

theorem finite_fibre_of_torsion {A : Type*} [CommGroup A] {m : ℕ}
    (h : {u : A | u ^ m = 1}.Finite) (y : Additive A) :
    {x : Additive A | m • x = y}.Finite := by
  have ht : {x : Additive A | m • x = 0}.Finite := by
    refine (h.image Additive.ofMul).subset ?_
    intro x hx
    change m • x = 0 at hx
    refine ⟨x.toMul, ?_, rfl⟩
    change x.toMul ^ m = 1
    simpa using congrArg (fun z : Additive A => z.toMul) hx
  by_cases hex : ∃ z : Additive A, m • z = y
  · obtain ⟨z, hz⟩ := hex
    refine (ht.image (fun t => t + z)).subset ?_
    intro x hx
    change m • x = y at hx
    refine ⟨x - z, ?_, sub_add_cancel _ _⟩
    change m • (x - z) = 0
    rw [smul_sub, hx, hz, sub_self]
  · refine (Set.finite_empty (α := Additive A)).subset ?_
    exact fun x hx => (hex ⟨x, hx⟩).elim

end Q472.Abelian
