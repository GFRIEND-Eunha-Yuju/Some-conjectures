import Q478.ArithDisc
import Mathlib.Computability.Partrec
import Mathlib.Topology.Defs.Basic

/-! Specialization of the prescribed-constant solver to the identity modification.
The finite input and the integer discriminant are supplied together. The geometric
construction of a valid code and the interpretation of its cut are separate. -/
namespace Q478.Arith

/-- The two heights use the identical presentation. The empty boundary contributes
zero and the tolerance is one. -/
theorem rational_points_in_cut {X : Type*} (rational cut : Set X)
    (disc : ℤ) (degree : ℕ) (hd : disc ≠ 0) (hn : 0 < degree)
    (height : X → ℝ)
    (correct : ∀ x ∈ rational, x ∉ cut →
      height x ≤ 0 + Real.log |(disc : ℝ)| / degree + 1 * height x +
        (prescribedConstant disc : ℝ)) :
    rational ⊆ cut := by
  intro x hx
  by_contra h
  exact cancel_height disc degree hd hn (height x)
    (by simpa only [zero_add, one_mul] using correct x hx h)

/-- One partial recursive function works simultaneously for all the encoded
instances. The second component of its input is the prescribed integer.
The cut itself is retained as a finite description of the exceptional set. -/
theorem uniform_exceptional_sets
    {Input Cut : Type} [Primcodable Input] [Primcodable Cut]
    {Problem : Type*} (X : Problem → Type*) [∀ p, TopologicalSpace (X p)]
    (encoded : Problem → Input → Prop) (rational : ∀ p, Set (X p))
    (exception : ∀ p, Cut → Set (X p)) (height : ∀ p, X p → ℝ)
    (disc : Problem → ℤ) (degree : Problem → ℕ)
    (hd : ∀ p, disc p ≠ 0) (hn : ∀ p, 0 < degree p)
    (solver : ∃ f : Input × ℤ →. Cut, Partrec f ∧
      ∀ p u, encoded p u → ∀ C : ℤ, ∃ e ∈ f (u, C),
        IsClosed (exception p e) ∧ exception p e ≠ Set.univ ∧
        ∀ x ∈ rational p, x ∉ exception p e →
          height p x ≤ 0 + Real.log |(disc p : ℝ)| / degree p +
            1 * height p x + (C : ℝ)) :
    ∃ f : Input × ℤ →. Cut, Partrec f ∧
      ∀ p u, encoded p u → ∃ e ∈ f (u, prescribedConstant (disc p)),
        IsClosed (exception p e) ∧ exception p e ≠ Set.univ ∧
          rational p ⊆ exception p e := by
  obtain ⟨f, hf, h⟩ := solver
  refine ⟨f, hf, ?_⟩
  intro p u hu
  obtain ⟨e, he, hc, hp, hineq⟩ := h p u hu (prescribedConstant (disc p))
  exact ⟨e, he, hc, hp, rational_points_in_cut _ _ _ _ (hd p) (hn p) (height p) hineq⟩

end Q478.Arith
