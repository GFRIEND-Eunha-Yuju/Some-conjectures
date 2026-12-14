import Q472.Lattice.TraceDual
import Q472.Lattice.TraceBasis
import Q472.Abelian.FieldRoots

/-!
Compute the trace dual by a search over the effective field carrier.
Only rational trace computations are used in the search. The abstract
trace pairing proves termination and identifies the computed dual.
-/

namespace Q472.Lattice.TraceReader

open Q472.FieldModel

variable {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)

def basis (i : Fin (Model.dimension A B)) : Spectrum.Scalars A B :=
  ⟨Pi.single i (1 : ℚ)⟩

private def trial (k : ℕ) : Spectrum.Scalars A B :=
  (Encodable.decode (α := Spectrum.Scalars A B) k).getD 0

private def test (j : Fin (Model.dimension A B)) (k : ℕ) : Bool :=
  decide (∀ i : Fin (Model.dimension A B),
    TraceBasis.trace A B (trial A B k * basis A B i) = if i = j then 1 else 0)

private theorem test_iff (j : Fin (Model.dimension A B)) (k : ℕ) :
    test A B j k = true ↔ ∀ i : Fin (Model.dimension A B),
      Algebra.trace ℚ _ (trial A B k * TraceBasis.basis A B i) =
        if i = j then 1 else 0 := by
  simp only [test, decide_eq_true_eq, TraceBasis.trace_eq, TraceBasis.basis_apply, basis]

private theorem succeeds (j : Fin (Model.dimension A B)) : ∃ k, test A B j k = true := by
  obtain ⟨y, hy⟩ := TraceDual.exists_dual (TraceBasis.basis A B) j
  exact ⟨Encodable.encode y, (test_iff A B j _).mpr
    (by simpa only [trial, Encodable.encodek, Option.getD_some] using hy)⟩

def dual (j : Fin (Model.dimension A B)) : Spectrum.Scalars A B :=
  trial A B (Nat.find (succeeds A B j))

theorem dual_eq (j : Fin (Model.dimension A B)) :
    dual A B j = (TraceBasis.basis A B).traceDual j :=
  TraceDual.unique (TraceBasis.basis A B) j _
    ((test_iff A B j _).mp (Nat.find_spec (succeeds A B j)))

/-- The same computed basis works for general univariate root extraction. -/
def fieldRoots : Q472.Abelian.FieldRoots.Data (Spectrum.Scalars A B) where
  n := Model.dimension A B
  basis := basis A B
  dual := dual A B
  valid := ⟨TraceBasis.basis A B, fun i => (TraceBasis.basis_apply A B i).symm,
    dual_eq A B⟩

end Q472.Lattice.TraceReader
