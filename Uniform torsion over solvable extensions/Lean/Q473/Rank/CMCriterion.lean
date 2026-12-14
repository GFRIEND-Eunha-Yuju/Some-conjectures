import Mathlib
import Q473.Rank.SplitModel

/-! From the dimensions in the simple-factor classification to repeated blocks. -/
namespace Q473.Rank

/-- The left side is the dimension of rational homology over the rationals.
Equality with the degree of the center would give a CM simple factor. -/
theorem multiplicity_gt_one_of_no_cm {g centerDegree moduleDim divisionDegree : ℕ}
    (hg : 0 < g)
    (hdim : moduleDim * divisionDegree ^ 2 * centerDegree = 2 * g)
    (hcm : centerDegree ≠ 2 * g) : 1 < moduleDim * divisionDegree := by
  have hp : 0 < moduleDim * divisionDegree := by
    have hm : moduleDim ≠ 0 := by
      intro h
      rw [h, zero_mul, zero_mul] at hdim
      omega
    have hs : divisionDegree ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at hdim
      omega
    exact Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hs)
  by_contra! hle
  have hone : moduleDim * divisionDegree = 1 := by omega
  have hm : moduleDim = 1 := Nat.eq_one_of_mul_eq_one_right hone
  have hs : divisionDegree = 1 := Nat.eq_one_of_mul_eq_one_left hone
  apply hcm
  simpa only [hm, hs, one_pow, one_mul] using hdim

/-- The indexing uses one component per central embedding. The copy count
is the number of columns times the dimension over the division algebra. -/
theorem hasRepeatedBlocks_of_no_cm {K ι B : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (I : B → Type) (g centerDegree t s : B → ℕ)
    [Fintype (Σ b, Fin (t b * s b) × I b)]
    (hg : ∀ b, 0 < g b)
    (hdim : ∀ b, t b * s b ^ 2 * centerDegree b = 2 * g b)
    (hcm : ∀ b, centerDegree b ≠ 2 * g b)
    (D : ∀ b, I b → I b → K)
    (P : Matrix (Σ b, Fin (t b * s b) × I b) ι K)
    (Q : Matrix ι (Σ b, Fin (t b * s b) × I b) K)
    (hQP : Q * P = 1)
    (hdecomp : P * M * Q = Matrix.of (repeatedBlocks (fun b => Fin (t b * s b)) D)) :
    HasRepeatedBlocks M := by
  refine ⟨B, fun b => Fin (t b * s b), I, inferInstance, D, P, Q, ?_, hQP, hdecomp⟩
  intro b
  have h := multiplicity_gt_one_of_no_cm (hg b) (hdim b) (hcm b)
  refine ⟨⟨⟨0, Nat.zero_lt_of_lt h⟩, ⟨1, h⟩, ?_⟩⟩
  intro heq
  exact Nat.zero_ne_one (congrArg Fin.val heq)

end Q473.Rank
