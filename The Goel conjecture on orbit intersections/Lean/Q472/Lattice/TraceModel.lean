import Q472.Lattice.TraceDecode
import Q472.Lattice.TraceReader

/-! Power fibre lists obtained from the two integer matrices alone. -/
namespace Q472.Lattice.TraceModel

open Q472.FieldModel

variable {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)

noncomputable def data : TraceSearch.Data (Spectrum.Scalars A B) :=
  TraceDecode.data (TraceReader.fieldRoots A B)

def roots : ℕ → (Spectrum.Scalars A B)ˣ → List (Spectrum.Scalars A B)ˣ :=
  TraceDecode.roots (TraceReader.fieldRoots A B)

theorem roots_eq : roots A B = TraceSearch.roots (data A B) := rfl

theorem covers (n : ℕ) (hn : 2 ≤ n) (x y : (Spectrum.Scalars A B)ˣ) (hy : y ^ n = x) :
    y ∈ roots A B n x :=
  TraceDecode.covers (TraceReader.fieldRoots A B) n hn x y hy

end Q472.Lattice.TraceModel
