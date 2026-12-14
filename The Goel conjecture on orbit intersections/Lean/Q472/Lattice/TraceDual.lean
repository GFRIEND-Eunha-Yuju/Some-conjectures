import Mathlib

/-!
Trace coordinates for the lattice search. A finite test on a rational
basis characterizes each dual element, and the resulting trace coordinates
recover every field element. The search supplies the basis and test data.
-/

namespace Q472.Lattice.TraceDual

variable {K : Type*} [Field K] [_root_.NumberField K] {n : ℕ}

theorem exists_dual (b : Module.Basis (Fin n) ℚ K) (j : Fin n) :
    ∃ y : K, ∀ i : Fin n, Algebra.trace ℚ K (y * b i) = if i = j then 1 else 0 :=
  ⟨b.traceDual j, b.trace_traceDual_mul j⟩

theorem unique (b : Module.Basis (Fin n) ℚ K) (j : Fin n) (y : K)
    (hy : ∀ i, Algebra.trace ℚ K (y * b i) = if i = j then 1 else 0) :
    y = b.traceDual j := by
  apply b.traceDual.repr.injective
  apply Finsupp.ext
  intro i
  rw [b.traceDual_repr_apply, b.traceDual_repr_apply, Algebra.traceForm_apply,
    Algebra.traceForm_apply, hy i, b.trace_traceDual_mul j i]

theorem recover (b : Module.Basis (Fin n) ℚ K) (v : Fin n → K)
    (hv : ∀ j i, Algebra.trace ℚ K (v j * b i) = if i = j then 1 else 0)
    (x : K) : (∑ j, (Algebra.trace ℚ K (v j * x)) • b j) = x := by
  refine Eq.trans ?_ (b.sum_repr x)
  apply Finset.sum_congr rfl
  intro j _
  have h := b.traceDual.traceDual_repr_apply x j
  rw [b.traceDual_traceDual, Algebra.traceForm_apply, mul_comm x] at h
  rw [unique b j (v j) (hv j), h]

end Q472.Lattice.TraceDual
