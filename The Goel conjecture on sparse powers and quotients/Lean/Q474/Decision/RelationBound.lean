import Q474.Decision.ProductBox
import Q474.Decision.RoundedRelation

namespace Q474.Decision

open FieldCode

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

/-- A list of rounded powers indexed by a set larger than the trace box has a collision. -/
theorem rounded_collision (a : K)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (A Y D : ℕ) (hA : 1 ≤ A) (hY : 1 ≤ Y) (hD : 0 < D)
    (ha : IsIntegral ℤ a) (haB : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ (A : ℝ))
    (x : ι → Kˣ) (hint : ∀ i, IsIntegral ℤ ((D : K) * (x i : K)))
    (hB : ∀ i, ∀ σ : K →+* ℂ, ‖σ (x i : K)‖ ≤ (Y : ℝ))
    (w : ι → ℤ) (hw : groupWord x w = 1)
    {M : ℕ} (hM : 0 < M) :
    let N := packingSize (minpoly ℚ a).natDegree A (Y ^ Fintype.card ι) (D ^ Fintype.card ι)
    ∃ b c : ℕ, b < c ∧ c ≤ N ∧
      groupWord x (fun i => rounded b M (w i)) = groupWord x (fun i => rounded c M (w i)) := by
  classical
  let N := packingSize (minpoly ℚ a).natDegree A (Y ^ Fintype.card ι) (D ^ Fintype.card ι)
  let t := fun b : Fin (N + 1) => fun i => rounded b.val M (w i)
  let f := fun b : Fin (N + 1) => ((groupWord x (t b) : Kˣ) : K)
  have he (b : Fin (N + 1)) : f b ^ M =
      ∏ i, (x i : K) ^ errorDigit b.val M (w i) := by
    simpa only [map_pow, map_prod, Units.coeHom_apply, f, t] using
      congrArg (Units.coeHom K) (rounded_power x w hw b.val hM)
  have hnot : ¬ Function.Injective f := by
    intro hh
    have hle (b : Fin (N + 1)) (i : ι) : errorDigit b.val M (w i) ≤ M :=
      (rounded_spec b.val hM (w i)).2.le
    have hcard := packing_bound a hgen A (Y ^ Fintype.card ι) (D ^ Fintype.card ι)
      hA (Nat.pow_pos hY) (Nat.pow_pos hD) ha haB f hh
      (fun b => scaled_product_integral hint hM _ (hle b) (he b))
      (fun b => scaled_product_bound hY hB hM _ (hle b) (he b))
    rw [Fintype.card_fin] at hcard
    exact Nat.not_succ_le_self N hcard
  unfold Function.Injective at hnot
  push Not at hnot
  obtain ⟨b, c, heq, hne⟩ := hnot
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨b.val, c.val, h, Nat.le_of_lt_succ c.isLt, Units.ext heq⟩
  · exact ⟨c.val, b.val, h, Nat.le_of_lt_succ b.isLt, Units.ext heq.symm⟩

/-- Every integer relation is a sum of relations in this computable finite box. -/
theorem relation_induction (a : K)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (A Y D : ℕ) (hA : 1 ≤ A) (hY : 1 ≤ Y) (hD : 0 < D)
    (ha : IsIntegral ℤ a) (haB : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ (A : ℝ))
    (x : ι → Kˣ) (hint : ∀ i, IsIntegral ℤ ((D : K) * (x i : K)))
    (hB : ∀ i, ∀ σ : K →+* ℂ, ‖σ (x i : K)‖ ≤ (Y : ℝ))
    (P : (ι → ℤ) → Prop) (hadd : ∀ u v, P u → P v → P (u + v))
    (hshort : ∀ u, groupWord x u = 1 →
      (∀ i, (u i).natAbs ≤ packingSize (minpoly ℚ a).natDegree A
        (Y ^ Fintype.card ι) (D ^ Fintype.card ι)) → P u)
    (w : ι → ℤ) (hw : groupWord x w = 1) : P w := by
  let N := packingSize (minpoly ℚ a).natDegree A (Y ^ Fintype.card ι) (D ^ Fintype.card ι)
  suffices ∀ M : ℕ, ∀ u, groupWord x u = 1 → (∀ i, (u i).natAbs ≤ M) → P u by
    exact this (Finset.univ.sup (fun i => (w i).natAbs)) w hw
      (fun i => Finset.le_sup (f := fun j => (w j).natAbs) (Finset.mem_univ i))
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro u hu hmax
    by_cases hM : M ≤ N
    · exact hshort u hu (fun i => (hmax i).trans hM)
    have hn := Nat.lt_of_not_ge hM
    obtain ⟨b, c, hbc, hc, he⟩ := rounded_collision a hgen A Y D hA hY hD ha haB x hint hB
      u hu (Nat.zero_le N |>.trans_lt hn)
    have hcm : c < M := hc.trans_lt hn
    let v := fun i => rounded b M (u i) - rounded c M (u i)
    have hv : groupWord x v = 1 := (groupWord_sub _ _ _).trans (div_eq_one.mpr he)
    have hv' : groupWord x (u - v) = 1 := by
      change groupWord x (fun i => u i - v i) = 1
      rw [groupWord_sub, hu, hv, div_one]
    have hl := ih (c - b) (by omega) v hv (fun i => (rounded_difference hbc hcm (hmax i)).1)
    have hr := ih (M - (c - b)) (by omega) (u - v) hv'
      (fun i => (rounded_difference hbc hcm (hmax i)).2)
    simpa using hadd _ _ hr hl

end Q474.Decision
