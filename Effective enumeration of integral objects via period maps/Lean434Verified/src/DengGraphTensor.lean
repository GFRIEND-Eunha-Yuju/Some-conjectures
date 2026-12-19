import DengGriffithsInclusion
import HiggsPluckerFrame

/-! # Actual graph-frame tensors and the Griffiths transition function

Use a common rank profile on both sides of an overlap, and order each set of
columns by the increasing equivalence of the corresponding finite ordinals.
The determinant is not computed in an auxiliary flag unrelated to the charts. -/
noncomputable section
open Module PiTensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000
namespace Positive.Active.Higgs.Plucker
open Deng.TensorBlocks
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {M : Model V} {N : Model W} {B Q : Flag M} {C R : Flag N} {e : V ≃ₗ[ℂ] W}
  (n : ℕ) (s : Finset ℤ) {r : ℤ → ℕ}

abbrev graphSizes (r : ℤ → ℕ) (a : Fin n × s) := r a.2

/-- All filtration steps in `s`, each with multiplicity `n`. -/
def graphTensor (hb : ∀ j, r j = stepRank B j) (Q : Flag M) : Flat (graphSizes n s r) V :=
  multiAlt (r := graphSizes n s r) (fun a i ↦ graphFrame B Q a.2 (finCongr (hb a.2) i))

theorem graphTensor_ne_zero (hb : ∀ j, r j = stepRank B j) (hq : Q ∈ B.hood) :
    graphTensor n s hb Q ≠ 0 := by
  let b (a : Fin n × s) := ((finBasis ℂ (B.fil a.2)).map (graphEquiv hq a.2)).reindex
    (finCongr (hb a.2)).symm
  have h : (fun (a : Fin n × s) (i : Fin (graphSizes n s r a)) ↦
      graphFrame B Q a.2 (finCongr (hb a.2) i)) =
      fun (a : Fin n × s) i ↦ (b a i : V) := by
    funext a i
    simp only [b, Basis.reindex_apply, Basis.map_apply, Equiv.symm_symm]
    rfl
  unfold graphTensor
  rw [h]
  exact multiAlt_ne_zero (r := graphSizes n s r) (U := fun a ↦ Q.fil a.2) b

private theorem columns_change (hb : ∀ j, r j = stepRank B j) (hc : ∀ j, r j = stepRank C j)
    (he : Carries e Q R) (hR : R ∈ C.hood) (p : ℤ) (j : Fin (r p)) :
    ∑ i, (markedChange e (fun q ↦ (hb q).symm.trans (hc q)) Q p).submatrix
        (finCongr (hb p)) (finCongr (hb p)) i j • graphFrame C R p (finCongr (hc p) i) =
      e (graphFrame B Q p (finCongr (hb p) j)) := by
  let h : SameStepRanks B C := fun q ↦ (hb q).symm.trans (hc q)
  have h' := markedChange_expansion h he hR p (finCongr (hb p) j)
  rw [← (finCongr (hb p)).sum_comp] at h'
  exact h'

theorem graphTensor_transport (hb : ∀ j, r j = stepRank B j) (hc : ∀ j, r j = stepRank C j)
    (he : Carries e Q R) (hR : R ∈ C.hood) :
    PiTensorProduct.map (fun _ : Slots (graphSizes n s r) ↦ e.toLinearMap) (graphTensor n s hb Q) =
    (∏ p ∈ s, (markedChange e (fun j ↦ (hb j).symm.trans (hc j)) Q p).det) ^ n •
      graphTensor n s hc R := by
  let h : SameStepRanks B C := fun q ↦ (hb q).symm.trans (hc q)
  let D (a : Fin n × s) := (markedChange e h Q a.2).submatrix (finCongr (hb a.2)) (finCongr (hb a.2))
  unfold graphTensor
  rw [multiAlt_transport (r := graphSizes n s r) e.toLinearMap _
    (fun a i ↦ graphFrame C R a.2 (finCongr (hc a.2) i)) D (fun a ↦ columns_change hb hc he hR a.2)]
  congr 1
  simp only [D, Matrix.det_submatrix_equiv_self, Fintype.prod_prod_type]
  change (∏ _ : Fin n, (∏ q : s, (markedChange e h Q q).det)) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.prod_attach s (fun p ↦ (markedChange e h Q p).det)]
  rfl

#print axioms graphTensor_ne_zero
#print axioms graphTensor_transport
end Positive.Active.Higgs.Plucker
end
