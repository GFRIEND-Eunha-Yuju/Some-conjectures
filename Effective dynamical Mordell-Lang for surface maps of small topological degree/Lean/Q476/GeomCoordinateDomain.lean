import Mathlib

/-!
# The domain of coordinate functions on an irreducible point set

On an affine chart the coordinates are functions.  Closedness is required
only for zero sets of polynomials in these functions.  The field itself
needs no topology.
-/

namespace Q476.GeomCoordinateDomain

variable {X K σ : Type*} [Field K]

/-- Evaluation in the function algebra agrees with evaluation at every point. -/
theorem aeval_apply (x : σ → X → K) (p : MvPolynomial σ K) (z : X) :
    MvPolynomial.aeval x p z = MvPolynomial.eval (fun i => x i z) p :=
  MvPolynomial.comp_aeval_apply x (Pi.evalAlgHom K (fun _ : X => K) z) p

/-- A function belongs to the coordinate algebra precisely when a single
polynomial represents it at all points. -/
theorem mem_adjoin_iff (x : σ → X → K) (f : X → K) :
    f ∈ Algebra.adjoin K (Set.range x) ↔
      ∃ p : MvPolynomial σ K, ∀ z, MvPolynomial.eval (fun i => x i z) p = f z := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, fun z => (aeval_apply x p z).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, funext fun z => (aeval_apply x p z).trans (hp z)⟩

variable [TopologicalSpace X]

theorem adjoin_closed_zero (x : σ → X → K)
    (hclosed : ∀ p : MvPolynomial σ K,
      IsClosed {z : X | MvPolynomial.eval (fun i => x i z) p = 0}) :
    ∀ f ∈ Algebra.adjoin K (Set.range x), IsClosed {z : X | f z = 0} := by
  intro f hf
  obtain ⟨p, hp⟩ := (mem_adjoin_iff x f).mp hf
  simpa only [hp] using hclosed p

/-- If a product vanishes everywhere, the two closed zero sets cover the
point set. Irreducibility forces one of them to contain every point. -/
theorem noZeroDivisors_of_closed_zero (B : Subalgebra K (X → K))
    (hirr : IsPreirreducible (Set.univ : Set X))
    (hclosed : ∀ f ∈ B, IsClosed {z : X | f z = 0}) :
    NoZeroDivisors B := by
  constructor
  intro f g hfg
  have cover : Set.univ ⊆ {z : X | f.val z = 0} ∪ {z : X | g.val z = 0} := by
    intro z _
    have h : f.val z * g.val z = 0 := congrArg (fun b : B => b.val z) hfg
    exact mul_eq_zero.mp h
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr _ _
      (hclosed f.val f.property) (hclosed g.val g.property) cover with hf | hg
  · exact Or.inl (Subtype.ext (funext fun z => hf (Set.mem_univ z)))
  · exact Or.inr (Subtype.ext (funext fun z => hg (Set.mem_univ z)))

theorem isDomain_of_closed_zero [Nonempty X] (B : Subalgebra K (X → K))
    (hirr : IsPreirreducible (Set.univ : Set X))
    (hclosed : ∀ f ∈ B, IsClosed {z : X | f z = 0}) :
    IsDomain B := by
  let : NoZeroDivisors B := noZeroDivisors_of_closed_zero B hirr hclosed
  let : Nontrivial B := by
    obtain ⟨z⟩ := ‹Nonempty X›
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    exact (zero_ne_one : (0 : K) ≠ 1) (congrArg (fun b : B => b.val z) h)
  exact NoZeroDivisors.to_isDomain B

theorem adjoin_isDomain [Nonempty X] (x : σ → X → K)
    (hirr : IsPreirreducible (Set.univ : Set X))
    (hclosed : ∀ p : MvPolynomial σ K,
      IsClosed {z : X | MvPolynomial.eval (fun i => x i z) p = 0}) :
    IsDomain (Algebra.adjoin K (Set.range x)) :=
  isDomain_of_closed_zero _ hirr (adjoin_closed_zero x hclosed)

end Q476.GeomCoordinateDomain
