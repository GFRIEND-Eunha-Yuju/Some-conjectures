import Q473.ModelBridge.Regular
import Q473.Rank.CMCriterion

/-! Simultaneous regular actions of the integral generators after scalar extension. -/

namespace Q473.ModelBridge

open Q473.Rank

variable {N σ : Type} [Fintype N]

/-- The common coordinates are fixed before any combination is chosen.
Each generator acts by left multiplication on the regular matrices.
The numerical conditions refer to a simple factor at each central embedding. -/
def RegularGenerators (A : σ → Matrix N N ℤ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    ∃ (B : Type) (_ : Fintype B) (I : B → Type) (f : ∀ b, Fintype (I b))
      (g centerDegree t s : B → ℕ)
      (e : (N → K) ≃ₗ[K] (∀ b, Fin (t b) → Matrix (I b) (Fin (s b)) K))
      (D : σ → ∀ b, Matrix (I b) (I b) K),
      letI := f
      (∀ b, 0 < g b) ∧
      (∀ b, t b * s b ^ 2 * centerDegree b = 2 * g b) ∧
      (∀ b, centerDegree b ≠ 2 * g b) ∧
      ∀ (a : σ) (v : N → K) (b : B) (u : Fin (t b)),
        e (((A a).map (fun z => (z : K))).mulVec v) b u = D a b * e v b u

variable [Fintype σ]

theorem linComb_mulVec {K : Type} [Field K]
    (A : σ → Matrix N N ℤ) (x : σ → K) (v : N → K) :
    (linComb A x).mulVec v =
      ∑ a, x a • ((A a).map (fun z => (z : K))).mulVec v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, linComb_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Extension from the integral generators to every combination in the same basis. -/
theorem RegularGenerators.hasRepeatedBlocks [DecidableEq N]
    {A : σ → Matrix N N ℤ} (hA : RegularGenerators A)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : σ → K) :
    HasRepeatedBlocks (linComb A x) := by
  obtain ⟨B, finB, I, finI, g, centerDegree, t, s, e, D, hg, hdim, hcm, hact⟩ := hA K
  letI : Fintype B := finB
  letI : ∀ b, Fintype (I b) := finI
  refine regular_hasRepeatedBlocks I t s
    (fun b => multiplicity_gt_one_of_no_cm (hg b) (hdim b) (hcm b))
    (linComb A x) (fun b => Matrix.of fun i j => ∑ a, x a * D a b i j) e ?_
  intro v b u
  apply Matrix.ext
  intro i j
  let entry : (N → K) →ₗ[K] K :=
    { toFun := fun w => e w b u i j
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hentry (a : σ) :
      entry (((A a).map (fun z => (z : K))).mulVec v) = (D a b * e v b u) i j :=
    congrArg (fun M : Matrix (I b) (Fin (s b)) K => M i j) (hact a v b u)
  change entry ((linComb A x).mulVec v) = _
  rw [linComb_mulVec, map_sum]
  simp only [map_smul, hentry, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Q473.ModelBridge
