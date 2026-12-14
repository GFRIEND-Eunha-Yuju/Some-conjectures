import Q472.Abelian.PolyRing
import Q472.Abelian.FormulaInputRings
import Q472.Arithmetic.Frame

/-! The two polynomial rings and the inclusion used by projective division. -/
namespace Q472.Abelian.PolyRing

def rings (K : Type*) [Field K] (d : ℕ) :
    FormulaInput.Rings K (Poly K d) (Poly K (d+1)) d where
  incl := incl K d
  X := X K
  z := X K 0
  base := ev
  aux := ev
  restrict := ev_incl
  aux_z v := ev_X v 0
  base_X := ev_X

theorem geometric (K : Type*) [Field K] (d : ℕ) : (rings K d).Geometric := by
  refine ⟨equiv K (d+1), equiv K d, ?_, ?_, ?_⟩
  · intro v r
    exact eval_incl v r
  · intro v
    change MvPolynomial.aeval v (value (X K (0 : Fin (d+1)))) = v 0
    rw [value_X, MvPolynomial.aeval_X]
  · intro v i
    change MvPolynomial.aeval v (value (X K i)) = v i
    rw [value_X, MvPolynomial.aeval_X]

/-- Coordinates in the supplied rational frame give an encoding of K. -/
def encodable {K : Type*} [Field K] [NumberField K] (field : Arithmetic.Frame K) :
    Encodable K :=
  Encodable.ofLeftInverse field.coord
    (fun v => ∑ i, (v i : K) * field.basis i) field.expand

end Q472.Abelian.PolyRing
