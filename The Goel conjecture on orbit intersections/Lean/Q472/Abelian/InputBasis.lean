import Q472.Arithmetic.Frame
import Q472.Abelian.FieldRoots
import Q472.Lattice.TraceDual

/-! Only rational coordinates and arithmetic are used to compute the trace dual
of the input field. No list of embeddings or dual basis is supplied. -/
namespace Q472.Abelian.InputBasis

open Q472.Arithmetic Q472.Lattice

variable {K : Type*} [Field K] [NumberField K] (F : Frame K)

theorem span : ⊤ ≤ Submodule.span ℚ (Set.range F.basis) := by
  intro x _
  rw [← F.expand x]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [← Rat.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

noncomputable def basis : Module.Basis (Fin F.n) ℚ K :=
  Module.Basis.mk F.independent (span F)

theorem basis_eq (i : Fin F.n) : basis F i = F.basis i := by
  simp [basis]

theorem repr (x : K) (i : Fin F.n) : (basis F).repr x i = F.coord x i := by
  have h : (∑ j, F.coord x j • basis F j) = x := by
    simpa only [Rat.smul_def, basis_eq] using F.expand x
  have e := congrArg (fun z => (basis F).repr z i) h
  simpa [Finsupp.single_apply] using e.symm

def trace (x : K) : ℚ := ∑ i, F.coord (x * F.basis i) i

theorem trace_eq (x : K) : trace F x = Algebra.trace ℚ K x := by
  rw [Algebra.trace_eq_matrix_trace (basis F), Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change _ = Algebra.leftMulMatrix (basis F) x i i
  rw [Algebra.leftMulMatrix_eq_repr_mul, repr, basis_eq]

def element (k : ℕ) : K :=
  let coords := (Encodable.decode (α := Fin F.n → ℚ) k).getD 0
  ∑ i, (coords i : K) * F.basis i

theorem complete (x : K) : element F (Encodable.encode (F.coord x)) = x := by
  simp only [element, Encodable.encodek, Option.getD_some, F.expand]

def test (j : Fin F.n) (k : ℕ) : Bool :=
  decide (∀ i : Fin F.n, trace F (element F k * F.basis i) = if i = j then 1 else 0)

theorem test_iff (j : Fin F.n) (k : ℕ) :
    test F j k = true ↔ ∀ i : Fin F.n, Algebra.trace ℚ K (element F k * basis F i) =
      if i = j then 1 else 0 := by
  simp only [test, decide_eq_true_eq, trace_eq, basis_eq]

theorem succeeds (j : Fin F.n) : ∃ k, test F j k = true := by
  obtain ⟨x,hx⟩ := TraceDual.exists_dual (basis F) j
  exact ⟨Encodable.encode (F.coord x), (test_iff F j _).mpr (by rwa [complete])⟩

def dual (j : Fin F.n) : K := element F (Nat.find (succeeds F j))

theorem dual_spec (j : Fin F.n) : dual F j = (basis F).traceDual j :=
  TraceDual.unique (basis F) j _ ((test_iff F j _).mp (Nat.find_spec (succeeds F j)))

def data : FieldRoots.Data K where
  n := F.n
  basis := F.basis
  dual := dual F
  valid := ⟨basis F, fun i => (basis_eq F i).symm, dual_spec F⟩

end Q472.Abelian.InputBasis

#print axioms Q472.Abelian.InputBasis.dual_spec
