import Q474.Decision.GraphCut
import Q474.Counter.OrbitPlaces

open OAI.NumberTheory.Vojta
open AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical
namespace Q474.Decision.FieldCode
open Q474.Counter
variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype α]
    {a : K} {rel : List Rational.Code} {n : ℕ}

theorem fieldScale_pos (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a rel) : 0 < fieldScale rel := by
  have hn : Module.finrank ℚ K = rel.length := by
    rw [Module.finrank_eq_card_basis (generatorBasis a hgen), Fintype.card_fin,hr.1]
  have hn' : 0 < rel.length := by rw [← hn]; exact Module.finrank_pos
  unfold fieldScale packingSize
  positivity

theorem projected_height_scale (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ b : α → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ j, g j ^ b j) ^ m))
    (S : Finset (Option α → ℤ)) (hS : 1 < (S.image (fun w => w ∘ some)).card) :
    4 ≤ (fieldScale rel : ℝ) * projectiveHeight (fun u : ↥S => ∏ j, g j ^ u.val (some j)) := by
  rw [projected_support_height]
  obtain ⟨u,hu,w,hw,hne⟩ := Finset.one_lt_card.mp hS
  have hn : (∏ j, g j ^ w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hg j)
  have h := fieldScale_correct hgen ha hr _ (hind (u - w) (sub_ne_zero.mpr hne))
  simp only [Pi.sub_apply, zpow_sub₀ (hg _), Finset.prod_div_distrib] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ratio_bound
    (fun i : ↥(S.image (fun b => b ∘ some)) => ∏ j, g j ^ i.val j) ⟨u,hu⟩ ⟨w,hw⟩ hn)
    (Nat.cast_nonneg _))

set_option maxHeartbeats 1700000 in
theorem graphCut_isolation (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (e : K →+* L)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ b : α → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ j, g j ^ b j) ^ m))
    (S : Fin n → Finset (Option α → ℤ)) (hS : ∀ i, (S i).Nonempty)
    (c : Fin n → (Option α → ℤ) → K)
    (i : Fin n) (hi : 1 < ((S i).image (fun w => w ∘ some)).card)
    (T : Finset (FinPlace L))
    (hT : ∀ v : FinPlace L, v ∉ T →
      (∀ r, ∀ u : ↥(S r), v.abv (e (c r u.val)) ≤ 1) ∧
      (∀ r, ∀ u : ↥(S r), v.abv (e (∏ j, g j ^ u.val (some j))) = 1))
    (l E W C R G m : ℕ)
    (hdeg : (∑ u : ↥(S i), (u.val none).natAbs) ≤ E)
    (hcost : (∑ r, localCost (coeffError (fun u : ↥(S r) => e (c r u.val)))) ≤ R)
    (hw : (∑ v ∈ T, primeWeight v) + normalizedLogDiscriminant L ≤ W)
    (hroots : (∑ j, height (g j)) ≤ G)
    (hm : graphCut (fieldScale rel) l E W C R < m)
    (z : Fin n → L) (hz : ∀ r, z r ≠ 0)
    (he : ∀ r, z r = ∑ u : ↥(S r), e (c r u.val) *
      ((m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m))
    (H : ℝ) (hH : H ≤ Real.log m + (m : ℝ) * ∑ j, height (g j))
    (h : (∑ r, projectiveHeight (fun u : ↥(S r) =>
      (m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m)) ≤
      radical (radicalPlaces T m z hz) z + (((l : ℝ) + 1) *
        (Real.log m + (∑ v ∈ T, primeWeight v) + (normalizedLogDiscriminant L +
          (1 / (errorDen (fieldScale rel) l G : ℝ)) * H)) + C)) :
    ∃ v : FinPlace L, v ∉ T ∧ v.valuation L (m : L) = 1 ∧
      (placeOrder v L).ord (z i) = 1 ∧ ∀ r, r ≠ i → (placeOrder v L).ord (z r) = 0 := by
  letI : ∀ r, Nonempty ↥(S r) := fun r => by
    obtain ⟨u,hu⟩ := hS r
    exact ⟨⟨u,hu⟩⟩
  refine time_isolation (σ := fun r => ↥(S r)) T m (Nat.zero_lt_of_lt hm)
    (fun _ u => u.val none) (fun _ u => e (∏ j, g j ^ u.val (some j)))
    (fun r u => e (c r u.val)) _ (fun _ _ => rfl) hT z hz he _ h i ?_
  rw [projectiveHeight_map]
  refine graphCut_gap _ l E W C R G m (fieldScale_pos hgen hr) hm _ _ _ _ _ H _
    (projected_height_scale hgen ha hr g hg hind _ hi) ?_ hcost hw hroots hH ?_
  · exact_mod_cast hdeg
  · exact le_of_eq (by ring)

end Q474.Decision.FieldCode
