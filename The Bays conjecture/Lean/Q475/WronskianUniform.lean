import Q475.Wronskian
import Q475.WronskianBound
import Q475.WronskianDet
import Q475.WronskianSpaces
import Q475.WronskianVal

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The bound is independent of the point in the block. -/
theorem wronskian_difference_bound (ι : Type*) [Fintype ι]
    (D : Derivation K F F)
    (hconst : ∀ z : F, D z = 0 → ∃ b : K, algebraMap K F b = z)
    (V W : Submodule K F) (hV : V.FG) (hW : W.FG)
    (ν : F → ℤ)
    (hsep : ∀ x y : F, x ≠ 0 → y ≠ 0 → ν x < ν y → x+y ≠ 0 ∧ ν (x+y) = ν x)
    (hsc : ∀ (a : K) (x : F), a ≠ 0 → x ≠ 0 → ν (a • x) = ν x)
    (hdiv : ∀ x y : F, x ≠ 0 → y ≠ 0 → ν (x/y) = ν x - ν y) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ a y : ι → F, (∀ i, a i ≠ 0) → (∀ i, y i ≠ 0) →
      (∀ i, a i ∈ V) → (∀ i, D (y i) / y i ∈ W) →
      (∑ i, a i * y i) = 0 →
      (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i * y i ≠ 0) →
      ∀ i j, |ν (y i) - ν (y j)| ≤ B := by
  obtain ⟨P, hP, hder⟩ := wronskianSpaces D V W hV hW (Fintype.card ι)
  obtain ⟨T, hT, hdet⟩ := fg_determinants P hP (Fintype.card ι)
  haveI : Module.Finite K T := Module.Finite.iff_fg.mpr hT
  obtain ⟨C, hC⟩ := ((finite_valuation_image ν hsep hsc T).image (fun z => |z|)).bddAbove
  have hv (z : F) (hz : z ∈ T) (hnz : z ≠ 0) : |ν z| ≤ max C 0 :=
    (hC (Set.mem_image_of_mem _ (Set.mem_image_of_mem ν
      (show z ∈ {x : F | x ∈ T ∧ x ≠ 0} from ⟨hz, hnz⟩)))).trans (le_max_left _ _)
  let B : ℤ := max C 0 + max C 0
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨2 * (Fintype.card ι : ℤ) * (B + 1), by positivity, ?_⟩
  intro a y ha hy haV hyW hz hmin
  refine circuit_bound (K := K) (fun i => a i * y i) (fun i => mul_ne_zero (ha i) (hy i))
    hz hmin (fun i => ν (y i)) B hB ?_
  intro n e c hinj hc he hli j
  have hn := Fintype.card_le_of_injective e hinj
  rw [Fintype.card_fin] at hn
  let x := fun k => a (e k) * y (e k)
  let z := fun k => y (e k)
  let M := normalizedDerivatives D x z
  have hM (σ : Fin n → Fin (n+1)) : (M.submatrix id σ).det ∈ T := by
    refine hdet n (by omega) _ ?_
    intro i k
    exact hder _ _ (hy (e (σ k))) (haV _) (hyW _) i.val (by omega)
  obtain ⟨σ, hσ, hs, hr⟩ := wronskian_circuit_ratio D hconst x z c
    (fun k => hy (e k)) hc he hli j
  have hratio : z j.succ / z 0 = (-(c 0 / c j.succ)) •
      ((M.submatrix id σ).det / (M.submatrix id Fin.succ).det) := by
    rw [Algebra.smul_def, map_neg, map_div₀]
    exact hr
  change |ν (z j.succ) - ν (z 0)| ≤ B
  rw [← hdiv _ _ (hy _) (hy _), hratio, hsc _ _ (neg_ne_zero.mpr
    (div_ne_zero (hc _) (hc _))) (div_ne_zero hσ hs), hdiv _ _ hσ hs]
  exact (abs_sub _ _).trans (add_le_add (hv _ (hM σ) hσ) (hv _ (hM Fin.succ) hs))

end Q475
