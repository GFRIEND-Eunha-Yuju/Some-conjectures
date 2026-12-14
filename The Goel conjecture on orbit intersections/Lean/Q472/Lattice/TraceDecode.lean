import Q472.Lattice.TraceIntegral
import Q472.Lattice.TraceScale
import Q472.Lattice.TraceSize
import Q472.Lattice.TraceSearch
import Q472.Abelian.FieldRoots

/-!
Clear the denominator of each member of the trace dual separately.
The integer box stores the traces against these integral readers.
Division by their scales recovers the ordinary rational coordinates.
-/
namespace Q472.Lattice.TraceDecode

open Q472.Abelian.FieldRoots

variable {K : Type*} [Field K] [_root_.NumberField K] [DecidableEq K] (D : Data K)

def weight (i : Fin D.n) : K := TraceScale.scale (D.dual i) * D.dual i

def bound : ℕ := ∑ i : Fin D.n, TraceSize.size (weight D i)

def decode (z : Fin D.n → ℤ) : K :=
  D.assemble fun i => (z i : ℚ) / (TraceScale.scalar (D.dual i) : ℚ)

private theorem read (i : Fin D.n) (x : K) (z : ℤ)
    (hz : (z : ℚ) = Algebra.trace ℚ K (weight D i * x)) :
    (z : ℚ) / (TraceScale.scalar (D.dual i) : ℚ) = Algebra.trace ℚ K (D.dual i * x) := by
  have h : TraceScale.scalar (D.dual i) ≠ 0 := by
    intro he
    apply TraceScale.scale_ne (D.dual i)
    rw [TraceScale.scale_eq, he, Int.cast_zero]
  apply (div_eq_iff (Int.cast_ne_zero.mpr h : (TraceScale.scalar (D.dual i) : ℚ) ≠ 0)).mpr
  rw [hz, weight, TraceScale.scale_eq, mul_assoc, ← zsmul_eq_mul, map_zsmul,
    zsmul_eq_mul, mul_comm]

private noncomputable def ordered : Fin D.n ≃ (K →ₐ[ℚ] ℂ) :=
  (Fintype.equivFinOfCardEq ((AlgHom.card ℚ K ℂ).trans D.degree)).symm

private theorem coordinates (x : K) (n : ℕ) (hn : 0 < n) (hx : IsIntegral ℤ (x ^ n)) :
    ∃ z : Fin D.n → ℤ, decode D z = x ∧
      ∀ j, (z j : ℂ) = ∑ i, ordered D i (weight D j) * ordered D i x := by
  choose z hz using fun j : Fin D.n =>
    TraceIntegral.trace_integer x n hn hx (weight D j) (TraceScale.cleared (D.dual j))
  refine ⟨z, ?_, ?_⟩
  · refine Eq.trans ?_ (D.recover x)
    exact congrArg D.assemble (funext fun i => read D i x (z i) (hz i))
  · intro j
    calc
      (z j : ℂ) = ((Algebra.trace ℚ K (weight D j * x) : ℚ) : ℂ) := by
        rw [← hz j, Rat.cast_intCast]
      _ = ∑ σ : K →ₐ[ℚ] ℂ, σ (weight D j * x) :=
        TraceIntegral.trace_complex (weight D j * x)
      _ = ∑ i, ordered D i (weight D j) * ordered D i x := by
        rw [← (ordered D).sum_comp (fun σ => σ (weight D j * x))]
        simp only [map_mul]

/-- The embeddings certify the bounds and coordinates. The evaluation of
the box below does not construct or approximate an embedding. -/
noncomputable def data : TraceSearch.Data K where
  degree := D.n
  width := D.n
  scale := TraceScale.scale
  scale_ne := TraceScale.scale_ne
  scale_int := TraceScale.scale_int
  cleared := TraceScale.cleared
  embeddings i := (ordered D i).toRingHom
  size := TraceSize.size
  estimate x i := TraceSize.estimate x (ordered D i).toRingHom
  weights j i := ordered D i (weight D j)
  weightBound := bound D
  weight_le := by
    intro j i
    refine (TraceSize.estimate (weight D j) (ordered D i).toRingHom).trans ?_
    apply Nat.cast_le.mpr
    exact Finset.single_le_sum (f := fun k => TraceSize.size (weight D k))
      (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  decode := decode D
  trace := coordinates D

def roots (n : ℕ) (x : Kˣ) : List Kˣ :=
  TraceBox.candidates
    (D.n * bound D * max 1 (TraceSize.size (TraceScale.scale (x : K) ^ n * (x : K))))
    (fun z => decode D z / TraceScale.scale (x : K))

theorem roots_eq : roots D = TraceSearch.roots (data D) := rfl

theorem covers (n : ℕ) (hn : 2 ≤ n) (x y : Kˣ) (hy : y ^ n = x) : y ∈ roots D n x :=
  TraceSearch.covers (data D) n hn x y hy

end Q472.Lattice.TraceDecode
