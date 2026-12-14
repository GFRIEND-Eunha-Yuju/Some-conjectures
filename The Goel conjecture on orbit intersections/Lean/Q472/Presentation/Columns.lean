import Mathlib

/-!
# Q472. Enumerating lattice maps and testing independence

All maps from the coefficient lattice to the generator lattice have an
integer column table. The finite test below supplies the two hypotheses of
`Geometry.ModP.injective_of_residue_test` from a rational fiber algorithm.
The algorithm for computing the fibers is an external input.
-/

namespace Q472.Presentation.Columns

variable {r s : ℕ}

def columns (u : Fin r → Fin s → ℤ) : (Fin r → ℤ) →+ (Fin s → ℤ) where
  toFun x := ∑ i : Fin r, x i • u i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem columns_of_hom (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) :
    ∃ u, columns u = ι := by
  refine ⟨fun i => ι (Pi.single i (1 : ℤ)), ?_⟩
  apply AddMonoidHom.ext
  intro x
  change (∑ i : Fin r, x i • ι (Pi.single i (1 : ℤ))) = ι x
  calc
    _ = ι (∑ i : Fin r, x i • (Pi.single i (1 : ℤ) : Fin r → ℤ)) := by
      simp only [map_sum, map_zsmul]
    _ = ι x := by
      apply congrArg ι
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [zsmul_eq_mul]
      · intro i _ hij
        simp [Pi.single_apply, hij, Ne.symm hij]
      · simp

variable {G : Type*} [AddCommGroup G]

/-- Reject moduli below two before consulting the geometric procedures. -/
def good (f : (Fin r → ℤ) →+ G) (p : ℕ) (noTorsion : ℕ → Bool)
    (divisible : ℕ → G → Bool) : Bool :=
  if 2 ≤ p then
    decide (noTorsion p = true ∧ ∀ a ∈ (Finset.univ : Finset (Fin r → Fin p)),
      divisible p (f (fun i => ((a i).val : ℤ))) = true → ∀ i, (a i).val = 0)
  else false

theorem good_iff (f : (Fin r → ℤ) →+ G) (p : ℕ) (noTorsion : ℕ → Bool)
    (divisible : ℕ → G → Bool) (hp : 2 ≤ p)
    (hfree : ∀ q : ℕ, 2 ≤ q → (noTorsion q = true ↔ ∀ b : G, (q : ℤ) • b = 0 → b = 0))
    (hdiv : ∀ q : ℕ, 2 ≤ q → ∀ z : G, (divisible q z = true ↔ ∃ b : G, (q : ℤ) • b = z)) :
    good f p noTorsion divisible = true ↔
      (∀ b : G, (p : ℤ) • b = 0 → b = 0) ∧
      (∀ a : Fin r → Fin p, (∃ b : G, (p : ℤ) • b = f (fun i => ((a i).val : ℤ))) →
        ∀ i, (a i).val = 0) := by
  simp only [good, if_pos hp, decide_eq_true_eq, Finset.mem_univ, true_implies,
    hfree p hp, hdiv p hp]

end Q472.Presentation.Columns
