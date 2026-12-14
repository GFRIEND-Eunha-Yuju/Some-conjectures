import Q473.ModelBridge.RationalHomology

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

variable {K : Type} [Field K] {A : AbelianVariety K}
  {P : AbelianVariety (AlgebraicClosure K)}

/-- Isogeny coordinates over the algebraic closure. The diagonal and sum
identities are between actual morphisms. No homology matrices occur. -/
structure IsogenyFactors (A : AbelianVariety K) (P : AbelianVariety (AlgebraicClosure K)) where
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  X : I → SimpleData A
  count : I → ℕ
  n : ℕ
  pos : 0 < n
  proj : ∀ b, Fin (count b) → GroundMap P (X b).B
  inc : ∀ b, Fin (count b) → GroundMap (X b).B P
  sum : groundSum (fun b => groundSum (fun i =>
    (inc b i).comp (proj b i))) = GroundMap.times P n
  diag : ∀ b i, (proj b i).comp (inc b i) = GroundMap.times (X b).B n
  off : ∀ b i j, i ≠ j → (proj b i).comp (inc b j) = groundZero _ _
  distinct : ∀ b c, b ≠ c → ∀ h : GroundMap (X c).B (X b).B, h = groundZero _ _
  allEnds : ∀ b (h : GroundMap (X b).B (X b).B),
    ∃ r : (X b).O, h.app (CMBasePoint _) = (X b).act r
  splits : ∀ b, (X b).AlgebraSplits

attribute [instance] IsogenyFactors.finite IsogenyFactors.dec

namespace IsogenyFactors
variable (s : IsogenyFactors A P) (H : RationalHomology (AlgebraicClosure K))
  (E : ∀ b, H.H (s.X b).B ≃ₗ[ℚ] (s.X b).V)

abbrev total := ∀ b, Fin (s.count b) → (s.X b).V

def forward : H.H P →ₗ[ℚ] s.total :=
  LinearMap.pi fun b => LinearMap.pi fun i =>
    (E b).toLinearMap.comp (H.map (s.proj b i))

def backward : s.total →ₗ[ℚ] H.H P where
  toFun x := ∑ b, ∑ i, H.map (s.inc b i) ((E b).symm (x b i))
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum]

theorem backward_forward (v : H.H P) :
    s.backward H E (s.forward H E v) = (s.n : ℚ) • v := by
  have h := congrArg (fun f => H.map f v) s.sum
  change H.map _ v = H.map _ v at h
  simp only [H.sum, H.comp, H.times] at h
  simpa [backward, forward] using h

theorem backward_single (b : s.I) (i : Fin (s.count b)) (v : (s.X b).V) :
    s.backward H E (Pi.single b (Pi.single i v)) =
      H.map (s.inc b i) ((E b).symm v) := by
  change ∑ c, ∑ j, H.map (s.inc c j)
    ((E c).symm ((Pi.single b (Pi.single i v) : s.total) c j)) = _
  rw [Finset.sum_eq_single b]
  · rw [Pi.single_eq_same, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  · intro c _ hc
    simp [Pi.single_eq_of_ne hc]
  · simp

theorem forward_backward (v : s.total) :
    s.forward H E (s.backward H E v) = (s.n : ℚ) • v := by
  funext b i
  change E b (H.map (s.proj b i)
    (∑ c, ∑ j, H.map (s.inc c j) ((E c).symm (v c j)))) = (s.n : ℚ) • v b i
  simp only [map_sum, ← H.comp]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single i]
    · rw [s.diag, H.times, map_smul, LinearEquiv.apply_symm_apply]
    · intro j _ hj
      rw [s.off b i j (Ne.symm hj), H.zero, map_zero]
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro j _
    rw [s.distinct b c (Ne.symm hc) ((s.proj b i).comp (s.inc c j)), H.zero, map_zero]
  · simp

end IsogenyFactors
end Q473.ModelBridge
