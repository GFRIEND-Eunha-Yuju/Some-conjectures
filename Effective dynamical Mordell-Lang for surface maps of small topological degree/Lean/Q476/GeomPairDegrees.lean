import Q476.GeomPairRank
import Q476.GeomPairSlope
import Q476.GeomDynamics

/-!
# Q476. Projection degrees of a curve of the inverse graph

The first projection generates its entire function field. The other
projection either contracts the curve or multiplies the degree of its
image by the degree of the induced extension of function fields.
-/

namespace Q476.GeomPairDegrees

open scoped Pointwise
open GeomPairSlope GeomProjection GeomFunctionField GeomFinitePowers

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Positive rank supplies finite dimensionality over the image field. -/
def ImageBound (V : Submodule K E) (Δ r : ℕ) : Prop :=
  V = 1 ∨
    (0 < Module.finrank (functionField V) E ∧
     Module.finrank (functionField V) E ≤ r ∧
     ∃ e : ℝ, e ≤ (Δ : ℝ) ∧ HasSlope (fun n : ℕ => Module.finrank K ↥(V ^ n)) e)

theorem affine_bounds (U V : Submodule K E) [FiniteDimensional K U] [FiniteDimensional K V]
    (Δ r : ℕ) (h1U : (1 : E) ∈ U) (h1V : (1 : E) ∈ V) (gen : functionField U = ⊤)
    (first : ∃ d : ℝ, 0 < d ∧ HasSlope (fun n : ℕ => Module.finrank K ↥(U ^ n)) d)
    (second : ImageBound V Δ r) {a b : ℕ} {c : ℝ} (aff : Affine U V (a : ℝ) (b : ℝ) c) :
    1 ≤ a ∧ b ≤ r * Δ := by
  have top : functionField (U * V) = ⊤ := by
    rw [functionField_mul U V h1U h1V, gen, top_sup_eq]
  constructor
  · obtain ⟨d, hd, slope⟩ := first
    have rank := GeomDynamics.top_rank U gen
    letI := finite_of_finrank_pos (functionField U) (lt_of_lt_of_eq Nat.zero_lt_one rank.symm)
    have ha := aff.left h1U h1V top slope
    rw [rank, Nat.cast_one, one_mul] at ha
    have pos : (0 : ℝ) < a := hd.trans_eq ha.symm
    show 0 < a
    exact_mod_cast pos
  · rcases second with scalar | ⟨pos, bound, e, he, slope⟩
    · have hb : (b : ℝ) = 0 := aff.right_scalar scalar
      have zero : b = 0 := by exact_mod_cast hb
      exact zero.trans_le (Nat.zero_le _)
    · letI := finite_of_finrank_pos (functionField V) pos
      have hb := aff.right h1U h1V top slope
      have hbound : (Module.finrank (functionField V) E : ℝ) ≤ r := Nat.cast_le.mpr bound
      have hreal : (b : ℝ) ≤ (r : ℝ) * Δ := by
        rw [hb]
        exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _))
      exact_mod_cast hreal

variable {X I J : Type*} [Fintype I] [Fintype J]

/-- The two integral degrees and the exact eventual affine equality
for the evaluated coordinate functions of the chart. -/
theorem pair_degrees (x : X → Fin 1 → I → K) (y : X → J → K)
    (m : MonomialOrder (Sigma (GeomGraphLinear.PadIndex I) ⊕ J))
    (R : Subalgebra K (X → K)) (hx : ∀ i, (fun z => x z 0 i) ∈ R)
    (hy : ∀ j, (fun z => y z j) ∈ R) (η : R →ₐ[K] E) (hη : Function.Injective η)
    (hE : Algebra.trdeg K E = 1) (U V : Submodule K E)
    (hU : U = Submodule.span K (Set.range fun i : I => η ⟨fun z => x z 0 i, hx i⟩))
    (hV : V = Submodule.span K (Set.range fun j : J => η ⟨fun z => y z j, hy j⟩))
    (Δ r : ℕ) (h1U : (1 : E) ∈ U) (h1V : (1 : E) ∈ V) (gen : functionField U = ⊤)
    (first : ∃ d : ℝ, 0 < d ∧ HasSlope (fun n : ℕ => Module.finrank K ↥(U ^ n)) d)
    (second : ImageBound V Δ r) :
    ∃ a b : ℕ, 1 ≤ a ∧ b ≤ r * Δ ∧ ∃ (c : ℝ) (N : ℕ), ∀ i j : ℕ, N ≤ i → N ≤ j →
      (Module.finrank K (GeomGraded.values (D := fun _ : Fin 1 => I) x y ![i] j) : ℝ) =
        a * (i : ℝ) + b * (j : ℝ) + c := by
  letI : FiniteDimensional K U := by
    rw [hU]
    exact Module.Finite.span_of_finite K (Set.finite_range _)
  letI : FiniteDimensional K V := by
    rw [hV]
    exact Module.Finite.span_of_finite K (Set.finite_range _)
  obtain ⟨a, b, c, N, hN⟩ := GeomPairRank.pair_linear x y m R hx hy η hη hE
  have aff : Affine U V (a : ℝ) (b : ℝ) c := by
    rw [hU, hV]
    exact ⟨N, hN⟩
  obtain ⟨ha, hb⟩ := affine_bounds U V Δ r h1U h1V gen first second aff
  refine ⟨a, b, ha, hb, c, N, ?_⟩
  intro i j hi hj
  rw [GeomPairRank.pair_eq_finrank x y R hx hy η hη i j]
  exact hN i j hi hj

end Q476.GeomPairDegrees
