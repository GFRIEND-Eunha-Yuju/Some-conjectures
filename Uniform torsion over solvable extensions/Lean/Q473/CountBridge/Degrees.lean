import Q473.CountBridge.Primitive
import Q473.CountBridge.SpecPoint
import Q473.Height.Counting

/-! # Passing from one monic separable polynomial at a time to all extensions -/

open CategoryTheory AlgebraicGeometry
open Q473.Height

namespace Q473.CountBridge

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}}

/-- The point type includes the condition that the point lies over the given base. -/
abbrev FieldPoints (y : Y ⟶ Spec (CommRingCat.of k))
    (R : Type u) [CommRing R] [Algebra k R] :=
  {a : Spec (CommRingCat.of R) ⟶ Y // a ≫ y = Spec.algebraMap k R}

/-- The bound may vary with the degree. The polynomial need not be irreducible.
This form applies to the full separable locus of the universal monic polynomial. -/
theorem bounded_degree_of_polynomials [CharZero k]
    (y : Y ⟶ Spec (CommRingCat.of k)) (D : ℕ)
    (perDegree : ∀ e : ℕ, 0 < e → e ≤ D → ∃ C : ℕ, ∀ f : Polynomial k,
      f.Monic → f.Separable → f.natDegree = e →
        PointBound (FieldPoints y (AdjoinRoot f)) C) :
    ∃ C : ℕ, ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L],
      Module.finrank k L ≤ D → PointBound (FieldPoints y L) C := by
  classical
  have uniform (e : Fin (D+1)) : ∃ C : ℕ, 0 < e.val → ∀ f : Polynomial k,
      f.Monic → f.Separable → f.natDegree = e.val →
        PointBound (FieldPoints y (AdjoinRoot f)) C := by
    by_cases he : 0 < e.val
    · obtain ⟨C, hC⟩ := perDegree e.val he (Nat.le_of_lt_succ e.isLt)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => (he h).elim⟩
  choose bound hbound using uniform
  refine ⟨Finset.univ.sup bound, ?_⟩
  intro L _ _ _ hL
  let e : Fin (D+1) := ⟨Module.finrank k L, Nat.lt_succ_of_le hL⟩
  obtain ⟨f, hm, hs, hd, ⟨equiv⟩⟩ := exists_primitive_presentation k L
  have pos : 0 < e.val := Module.finrank_pos
  have h := hbound e pos f hm hs hd
  let p := specPointEquiv equiv y
  exact (h.of_surjective p p.surjective).mono
    (Finset.le_sup (f := bound) (Finset.mem_univ e))

end Q473.CountBridge
