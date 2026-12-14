import Mathlib
import Q473.Rank.Restriction
import Q473.Limit.RankOne

/-! Changing the integral model after restricting the action to a subgroup. -/

namespace Q473.PrimeBridge

open Q473.Rank Q473.Limit

variable {G I N k L : Type} [Group G] [Fintype I] [Fintype N]
  [Field k] [Field L] [Algebra k L]

/-- Use the same change of coordinates in each copy of the base space. -/
def blockChange (P : Matrix N N k) : (I × N → k) →ₗ[k] (I × N → k) where
  toFun := diagonalBlocks P
  map_add' x y := by
    funext p
    simp only [diagonalBlocks, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext p
    change (∑ b, P p.2 b * (c * x (p.1, b))) = c * ∑ b, P p.2 b * x (p.1, b)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem diagonalBlocks_comp (P Q : Matrix N N k) (x : I × N → k) :
    diagonalBlocks P (diagonalBlocks Q x) = diagonalBlocks (P * Q) x := by
  funext p
  change (P.mulVec (Q.mulVec (fun b => x (p.1, b)))) p.2 =
    ((P * Q).mulVec (fun b => x (p.1, b))) p.2
  rw [Matrix.mulVec_mulVec]

theorem diagonalBlocks_id [DecidableEq N] (x : I × N → k) :
    diagonalBlocks (1 : Matrix N N k) x = x := by
  funext p
  change ((1 : Matrix N N k).mulVec (fun b => x (p.1, b))) p.2 = x p
  rw [Matrix.one_mulVec]

/-- The combined image of the transported subspace is exactly the transported line. -/
theorem blockChange_line (P : Matrix N N k) (β : I → L) (v : N → L)
    (W : Submodule k (I × N → k))
    (hline : combineBlocks β '' (W : Set (I × N → k)) =
      Set.range (fun c : L => fun a => c * v a)) :
    combineBlocks β '' (W.map (blockChange P) : Set (I × N → k)) =
      Set.range (fun c : L => fun a => c * (P.map (algebraMap k L)).mulVec v a) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hmem : combineBlocks β x ∈ combineBlocks β '' (W : Set (I × N → k)) :=
      ⟨x, hx, rfl⟩
    rw [hline] at hmem
    obtain ⟨c, hc⟩ := hmem
    change c • v = combineBlocks β x at hc
    refine ⟨c, ?_⟩
    change c • (P.map (algebraMap k L)).mulVec v = combineBlocks β (diagonalBlocks P x)
    rw [combineBlocks_diagonal, ← hc, Matrix.mulVec_smul]
  · rintro ⟨c, rfl⟩
    have hmem : c • v ∈ combineBlocks β '' (W : Set (I × N → k)) := by
      rw [hline]
      exact ⟨c, rfl⟩
    obtain ⟨x, hx, hcx⟩ := hmem
    refine ⟨diagonalBlocks P x, ⟨x, hx, rfl⟩, ?_⟩
    change combineBlocks β (diagonalBlocks P x) = c • (P.map (algebraMap k L)).mulVec v
    rw [combineBlocks_diagonal, hcx, Matrix.mulVec_smul]

/-- A left inverse over the ground field already preserves nonvanishing on
the combined image, even for a family of coefficients that is not a basis. -/
theorem blockChange_ne_zero [DecidableEq N] (P Q : Matrix N N k) (hQP : Q * P = 1)
    (β : I → L) (v : N → L) (W : Submodule k (I × N → k)) (hv : v ≠ 0)
    (hline : combineBlocks β '' (W : Set (I × N → k)) =
      Set.range (fun c : L => fun a => c * v a)) :
    (P.map (algebraMap k L)).mulVec v ≠ 0 := by
  have hmem : v ∈ combineBlocks β '' (W : Set (I × N → k)) := by
    rw [hline]
    exact ⟨1, funext fun a => one_mul (v a)⟩
  obtain ⟨x, _, hx⟩ := hmem
  intro hzero
  apply hv
  calc
    v = combineBlocks β (diagonalBlocks Q (diagonalBlocks P x)) := by
      rw [diagonalBlocks_comp, hQP, diagonalBlocks_id, hx]
    _ = 0 := by
      rw [combineBlocks_diagonal, combineBlocks_diagonal, hx, hzero, Matrix.mulVec_zero]

/-- A subgroup-dependent basis may be chosen after the stable power and
the extension-field line have been obtained. -/
theorem transport_stable_power [DecidableEq N] (H : Subgroup G)
    (ρ ρ' : G →* Matrix N N k) (P Q : Matrix N N k) (hQP : Q * P = 1)
    (hinter : ∀ g ∈ H, P * ρ g = ρ' g * P)
    (β : I → L) (v : N → L) (W : Submodule k (I × N → k)) (hv : v ≠ 0)
    (hstable : ∀ g ∈ H, Set.MapsTo (diagonalBlocks (I := I) (ρ g))
      (W : Set (I × N → k)) (W : Set (I × N → k)))
    (hline : combineBlocks β '' (W : Set (I × N → k)) =
      Set.range (fun c : L => fun a => c * v a)) :
    ∃ W' : Submodule k (I × N → k),
      (P.map (algebraMap k L)).mulVec v ≠ 0 ∧
      (∀ g ∈ H, Set.MapsTo (diagonalBlocks (I := I) (ρ' g))
        (W' : Set (I × N → k)) (W' : Set (I × N → k))) ∧
      combineBlocks β '' (W' : Set (I × N → k)) =
        Set.range (fun c : L => fun a => c * (P.map (algebraMap k L)).mulVec v a) := by
  refine ⟨W.map (blockChange P), blockChange_ne_zero P Q hQP β v W hv hline,
    ?_, blockChange_line P β v W hline⟩
  rintro g hg _ ⟨x, hx, rfl⟩
  refine ⟨diagonalBlocks (ρ g) x, hstable g hg hx, ?_⟩
  change diagonalBlocks P (diagonalBlocks (ρ g) x) =
    diagonalBlocks (ρ' g) (diagonalBlocks P x)
  rw [diagonalBlocks_comp, diagonalBlocks_comp, hinter g hg]

end Q473.PrimeBridge
