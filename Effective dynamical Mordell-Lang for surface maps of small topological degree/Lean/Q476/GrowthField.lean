import Mathlib
import Q476.GrowthProjective
import Q476.GrowthNormSearch
import Q476.GrowthLinearInterval

/-! From fixed number-field operations to the pointwise height algorithm.
    Only the conjugates of the integral basis require real approximations. -/

namespace Q476.Growth

open NumberField Algo

structure FieldData (K : Type*) [Field K] [NumberField K] where
  rank : ℕ
  rank_eq : rank = Module.finrank ℚ K
  den : K → ℕ
  num : K → 𝓞 K
  positive : ∀ x, den x ≠ 0
  fraction : ∀ x, (den x : K) * x = (num x : K)
  table : Fin rank → 𝓞 K
  encode : 𝓞 K → Fin rank → ℤ
  realPart : Fin rank → Fin rank → RatInterval
  imagPart : Fin rank → Fin rank → RatInterval
  correct : ∃ (b : Module.Basis (Fin rank) ℤ (𝓞 K)) (e : Fin rank ≃ (K →+* ℂ)),
    (∀ i, table i = b i) ∧ (∀ y j, encode y j = b.repr y j) ∧
    (∀ i j, (realPart i j).Encloses (e i (b j : K)).re) ∧
    (∀ i j, (imagPart i j).Encloses (e i (b j : K)).im)

namespace FieldData

variable {K : Type*} [Field K] [NumberField K] {d : ℕ} (data : FieldData K)

def integral (p : NormalPoint K d) : Fin d → 𝓞 K :=
  clearCoordinates (fun i => data.den (p.val i)) (fun i => data.num (p.val i))

theorem integral_ne_zero (p : NormalPoint K d) : data.integral p ≠ 0 :=
  clearCoordinates_nonzero (x := p.val) (den := fun i => data.den (p.val i))
    (num := fun i => data.num (p.val i)) (normalPoint_ne_zero p)
    (fun i => data.positive _) (fun i => data.fraction _)

def generators (p : NormalPoint K d) : Matrix (Fin data.rank) (Fin d × Fin data.rank) ℤ :=
  Matrix.of fun i jk => data.encode (data.integral p jk.1 * data.table jk.2) i

theorem generators_eq (p : NormalPoint K d)
    {b : Module.Basis (Fin data.rank) ℤ (𝓞 K)}
    (table : ∀ i, data.table i = b i) (encode : ∀ y j, data.encode y j = b.repr y j) :
    data.generators p = b.toMatrix
      (fun jk : Fin d × Fin data.rank => data.integral p jk.1 * b jk.2) := by
  ext i jk
  rw [generators, Matrix.of_apply, table, encode, Module.Basis.toMatrix_apply]

theorem search_halts (p : NormalPoint K d) : ∃ A, SquarePresentation (data.generators p) A := by
  obtain ⟨b, _, table, encode, _, _⟩ := data.correct
  exact generator_matrix_halts b (data.integral_ne_zero p) (data.generators_eq p table encode)

def norm (p : NormalPoint K d) : ℕ :=
  normFromMatrix (searchSquare (data.generators p) (data.search_halts p)).val

theorem norm_eq (p : NormalPoint K d) :
    data.norm p = (Ideal.span (Set.range (data.integral p))).absNorm := by
  obtain ⟨b, _, table, encode, _, _⟩ := data.correct
  exact searched_norm_correct b (data.integral_ne_zero p)
    (data.generators_eq p table encode) (data.search_halts p)

def sizes (p : NormalPoint K d) (i : Fin data.rank) (j : Fin d) : RatInterval :=
  complexSize (linearInterval (data.encode (data.integral p j)) (data.realPart i))
    (linearInterval (data.encode (data.integral p j)) (data.imagPart i))

/-- One number-field presentation supplies the arithmetic at every point,
    including points reached only after the search has started. -/
def input (P : NormalPoint K d) (charts : List (Fin d → PolyExpr (Fin d) K))
    (homogeneous : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n)
    (target : List (PolyExpr (Fin d) K)) (projected : List (List (PolyExpr (Fin d) K)))
    (b degree tripleCoeff pairCoeff : ℕ)
    (hb : 1 ≤ b) (triplePos : 0 < tripleCoeff) (pairPos : 0 < pairCoeff) :
    ProjectiveInput K d where
  P := P
  charts := charts
  homogeneous := homogeneous
  target := target
  projected := projected
  rank := data.rank
  rank_eq := data.rank_eq
  sizes := data.sizes
  norm := data.norm
  correct := by
    intro p
    obtain ⟨basis, e, _, encode, re, im⟩ := data.correct
    have nz : (∏ j, data.den (p.val j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => data.positive _
    refine ⟨e, data.integral p, ((∏ j, data.den (p.val j) : ℕ) : K),
      data.integral_ne_zero p, by exact_mod_cast nz, ?_, ?_, data.norm_eq p⟩
    · exact clearCoordinates_scale p.val (fun i => data.den (p.val i))
        (fun i => data.num (p.val i)) (fun i => data.fraction _)
    · intro i j
      exact complexSize_encloses (z := e i (data.integral p j : K))
        (linearInterval_re basis (e i) (data.integral p j) (encode _) (re i))
        (linearInterval_im basis (e i) (data.integral p j) (encode _) (im i))
  b := b
  degree := degree
  tripleCoeff := tripleCoeff
  pairCoeff := pairCoeff
  hb := hb
  triplePos := triplePos
  pairPos := pairPos

end FieldData

end Q476.Growth
