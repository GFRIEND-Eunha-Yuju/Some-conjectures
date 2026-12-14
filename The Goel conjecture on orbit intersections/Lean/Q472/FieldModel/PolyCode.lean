import Q472.FieldModel.Lists
import Q472.Spectrum.Polynomial
import Q472.Spectrum.Verify

/-!
# Computing the coordinate polynomials of a primary orbit

The matrix, root and primary vector determine a coefficient list for each
coordinate. The procedures below use field operations, repeated matrix action
and list arithmetic. Polynomial expressions occur only in the specifications.
-/

namespace Q472.FieldModel.PolyCode

open Q472.Spectrum

variable {K ι : Type*}

section Ring

variable [CommRing K]

def sumCodes (p : ι → List K) : List ι → List K
  | [] => []
  | i :: rest => Lists.add (p i) (sumCodes p rest)

theorem sumCodes_spec (p : ι → List K) (s : List ι) :
    Lists.poly (sumCodes p s) = (s.map (fun i => Lists.poly (p i))).sum := by
  induction s with
  | nil => simp [sumCodes]
  | cons i s ih => simp [sumCodes, Lists.poly_add, ih]

def total [Fintype ι] [LinearOrder ι] (p : ι → List K) : List K :=
  sumCodes p (Finset.univ.sort (· ≤ ·))

theorem total_spec [Fintype ι] [LinearOrder ι] (p : ι → List K) :
    Lists.poly (total p) = ∑ i, Lists.poly (p i) := by
  rw [total, sumCodes_spec,
    ← List.sum_toFinset (fun i => Lists.poly (p i))
      ((Finset.univ : Finset ι).sort_nodup (· ≤ ·)),
    Finset.sort_toFinset]

def combine [Fintype ι] [LinearOrder ι] (row : ι → K) (p : ι → List K) : List K :=
  total (fun l => Lists.scale (row l) (p l))

theorem combine_spec [Fintype ι] [LinearOrder ι] (row : ι → K) (p : ι → List K) :
    Lists.poly (combine row p) = ∑ l, Polynomial.C (row l) * Lists.poly (p l) := by
  simp only [combine, total_spec, Lists.poly_scale]

def falling : ℕ → List K
  | 0 => [1]
  | j + 1 => Lists.mul (falling j) [-(j : K), 1]

theorem falling_spec (j : ℕ) :
    Lists.poly (falling (K := K) j) = descPochhammer K j := by
  induction j with
  | zero => simp [falling, descPochhammer_zero]
  | succ j ih =>
    rw [falling, Lists.poly_mul, ih, descPochhammer_succ_right]
    simp [sub_eq_add_neg, add_comm]

end Ring

variable [Field K]

def weight (a : K) (j : ℕ) : List K :=
  Lists.scale ((a ^ j)⁻¹) (Lists.scale ((j.factorial : K)⁻¹) (falling j))

theorem weight_spec (a : K) (j : ℕ) :
    Lists.poly (weight a j) = PolynomialOrbit.weight a j := by
  rw [weight, Lists.poly_scale, Lists.poly_scale, falling_spec, PolynomialOrbit.weight,
    mul_comm]

variable [Fintype ι] [DecidableEq ι]

def coord (T : Matrix ι ι K) (a : K) (v : ι → K) (d : ℕ) (l : ι) : List K :=
  total (fun i : Fin (d + 1) =>
    Lists.scale (Verify.chain T a v i.val l) (weight a i.val))

theorem coord_spec (T : Matrix ι ι K) (a : K) (v : ι → K) (d : ℕ) (l : ι) :
    Lists.poly (coord T a v d l) = PolynomialOrbit.poly T.toLin' a v d l := by
  classical
  rw [coord, total_spec, PolynomialOrbit.poly]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Lists.poly_scale, Verify.chain_eq, weight_spec, mul_comm]

end Q472.FieldModel.PolyCode
