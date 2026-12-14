import Mathlib
import Q473.Group.MatrixOrbit
import Q473.Limit.RankOne

/-! Restrict a bounded-degree eigenline to a stable subgroup of a power. -/
namespace Q473.Rank

open Q473.Limit Q473.GroupTheory

variable {I N k L : Type} [Fintype I] [Fintype N] [Field k] [Field L] [Algebra k L]

def diagonalBlocks (A : Matrix N N k) (x : I × N → k) : I × N → k :=
  fun p => ∑ b, A p.2 b * x (p.1, b)

theorem combineBlocks_diagonal (β : I → L) (A : Matrix N N k) (x : I × N → k) :
    combineBlocks β (diagonalBlocks A x) =
      (A.map (algebraMap k L)).mulVec (combineBlocks β x) := by
  funext a
  change (∑ i, β i * algebraMap k L (∑ b, A a b * x (i, b))) =
    ∑ b, algebraMap k L (A a b) * (∑ i, β i * algebraMap k L (x (i, b)))
  simp only [map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eigenline_restriction_stable (β : Module.Basis I k L)
    (A : Matrix N N k) (v : N → L) (c : L)
    (h : (A.map (algebraMap k L)).mulVec v = c • v) :
    Set.MapsTo (diagonalBlocks (I := I) A)
      (restrictedLine β v : Set (I × N → k)) (restrictedLine β v : Set (I × N → k)) := by
  intro x hx
  change combineBlocks β x ∈ Submodule.span L ({v} : Set (N → L)) at hx
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
  change combineBlocks β (diagonalBlocks A x) ∈ Submodule.span L ({v} : Set (N → L))
  rw [combineBlocks_diagonal, ← ha, Matrix.mulVec_smul, h, smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩

/-- The subgroup index and the power are bounded before passing to any
quotient isogeny. Its kernel may be taken to be the stable submodule W. -/
theorem stable_power_of_derived_fix {G : Type} [Group G] [Finite G]
    [DecidableEq N] [Nonempty N] [Finite k] (A : G →* Matrix N N k)
    (x : N → k) (hx : x ≠ 0) (h : ℕ)
    (hfix : ∀ g ∈ Subgroup.derivedSeries G h, (A g).mulVec x = x)
    (n : ℕ) (hdim : Fintype.card N ≤ n) :
    ∃ H : Subgroup G, H.index ≤ solvableLineBound n ∧
      ∃ (L : IntermediateField k (AlgebraicClosure k)) (r : ℕ), r ≤ Fintype.card N ∧
        ∃ (β : Module.Basis (Fin r) k L) (v : N → L) (W : Submodule k (Fin r × N → k)),
          v ≠ 0 ∧ (∀ g ∈ H, Set.MapsTo (diagonalBlocks (I := Fin r) (A g))
            (W : Set (Fin r × N → k)) (W : Set (Fin r × N → k))) ∧
          combineBlocks β '' (W : Set (Fin r × N → k)) =
            Set.range (fun c : L => fun a => c * v a) := by
  obtain ⟨H, hH, L, hfinite, hdegree, v, hv, heigen⟩ :=
    finite_field_line_of_derived_fix A x hx h hfix n hdim
  letI : FiniteDimensional k L := hfinite
  let β := Module.finBasis k L
  refine ⟨H, hH, L, Module.finrank k L, hdegree, β, v, restrictedLine β v,
    hv, ?_, image_restrictedLine β v⟩
  intro g hg
  obtain ⟨c, hc⟩ := heigen g hg
  exact eigenline_restriction_stable β (A g) v c hc

end Q473.Rank
