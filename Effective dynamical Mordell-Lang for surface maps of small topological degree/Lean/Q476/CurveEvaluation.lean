import Q476.CurveGenericValues

/-! Generic coordinates determine evaluation up to finitely many exceptions
for each rational function. Equality of two presentations is a single
polynomial relation after clearing the two denominators. -/

namespace Q476.CurveEvaluation

open Filter MvPolynomial

variable {K F X : Type*} [Field K] [Field F] [Algebra K F] {d : ℕ}

private theorem fraction (a : Fin d → F)
    (gen : IntermediateField.adjoin K (Set.range a) = ⊤) (t : F) :
    ∃ p q : MvPolynomial (Fin d) K, aeval a q ≠ 0 ∧ t = aeval a p / aeval a q := by
  have mem : t ∈ IntermediateField.adjoin K (Set.range a) := by rw [gen]; trivial
  refine IntermediateField.adjoin_induction K
    (motive := fun s _ => ∃ p q : MvPolynomial (Fin d) K,
      aeval a q ≠ 0 ∧ s = aeval a p / aeval a q) ?_ ?_ ?_ ?_ ?_ mem
  · rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
  · intro c
    exact ⟨C c, 1, by simp, by simp⟩
  · rintro u v _ _ ⟨p, q, hq, hu⟩ ⟨r, s, hs, hv⟩
    refine ⟨p * s + q * r, q * s, by rw [map_mul]; exact mul_ne_zero hq hs, ?_⟩
    rw [hu, hv, div_add_div _ _ hq hs, map_add, map_mul, map_mul, map_mul]
  · rintro u _ ⟨p, q, hq, hu⟩
    by_cases h : u = 0
    · exact ⟨0, 1, by simp, by simp [h]⟩
    have hp : aeval a p ≠ 0 := fun hz => h (by rw [hu, hz, zero_div])
    exact ⟨q, p, hp, by rw [hu, inv_div]⟩
  · rintro u v _ _ ⟨p, q, hq, hu⟩ ⟨r, s, hs, hv⟩
    refine ⟨p * r, q * s, by rw [map_mul]; exact mul_ne_zero hq hs, ?_⟩
    rw [hu, hv, div_mul_div_comm, map_mul, map_mul]

private theorem fraction_agrees (a : Fin d → F) (w : X → Fin d → K)
    (zero : ∀ p : MvPolynomial (Fin d) K, ∀ᶠ x in cofinite,
      (aeval a p = 0 ↔ eval (w x) p = 0))
    (p q r s : MvPolynomial (Fin d) K) (hq : aeval a q ≠ 0) (hs : aeval a s ≠ 0)
    (eq : aeval a p / aeval a q = aeval a r / aeval a s) :
    ∀ᶠ x in cofinite, eval (w x) p / eval (w x) q = eval (w x) r / eval (w x) s := by
  have vanish : aeval a (p * s - r * q) = 0 := by
    rw [map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff hq hs).mp eq
  filter_upwards [zero q, zero s, zero (p * s - r * q)] with x hqx hsx hx
  apply (div_eq_div_iff (mt hqx.mpr hq) (mt hsx.mpr hs)).mpr
  have cross := hx.mp vanish
  rwa [map_sub, map_mul, map_mul, sub_eq_zero] at cross

theorem exists_evaluation (a : Fin d → F) (w : X → Fin d → K)
    (gen : IntermediateField.adjoin K (Set.range a) = ⊤)
    (zero : ∀ p : MvPolynomial (Fin d) K, ∀ᶠ x in cofinite,
      (aeval a p = 0 ↔ eval (w x) p = 0)) :
    ∃ E : CurveGenericValues.Evaluation K F X,
      ∀ i, ∀ᶠ x in cofinite, w x i = E.value (a i) x := by
  choose p q valid using fraction a gen
  let value (t : F) (x : X) := eval (w x) (p t) / eval (w x) (q t)
  have recover (t : F) (r s : MvPolynomial (Fin d) K) (hs : aeval a s ≠ 0)
      (ht : t = aeval a r / aeval a s) :
      ∀ᶠ x in cofinite, value t x = eval (w x) r / eval (w x) s :=
    fraction_agrees a w zero (p t) (q t) r s (valid t).1 hs ((valid t).2.symm.trans ht)
  have const (c : K) : ∀ᶠ x in cofinite, value (algebraMap K F c) x = c := by
    simpa only [eval_C, map_one, div_one] using
      recover (algebraMap K F c) (C c) 1 (by simp) (by simp)
  have add (s t : F) : ∀ᶠ x in cofinite, value (s + t) x = value s x + value t x := by
    have den : aeval a (q s * q t) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero (valid s).1 (valid t).1
    have sum := recover (s + t) (p s * q t + q s * p t) (q s * q t) den (by
      conv_lhs => rw [(valid s).2, (valid t).2, div_add_div _ _ (valid s).1 (valid t).1]
      rw [map_add, map_mul, map_mul, map_mul])
    filter_upwards [sum, zero (q s), zero (q t)] with x h hs ht
    rw [h, map_add, map_mul, map_mul, map_mul]
    exact (div_add_div _ _ (mt hs.mpr (valid s).1) (mt ht.mpr (valid t).1)).symm
  have mul (s t : F) : ∀ᶠ x in cofinite, value (s * t) x = value s x * value t x := by
    have den : aeval a (q s * q t) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero (valid s).1 (valid t).1
    have product := recover (s * t) (p s * p t) (q s * q t) den (by
      conv_lhs => rw [(valid s).2, (valid t).2, div_mul_div_comm]
      rw [map_mul, map_mul])
    simpa only [value, map_mul, div_mul_div_comm] using product
  refine ⟨⟨value, const, add, mul⟩, ?_⟩
  intro i
  filter_upwards [recover (a i) (MvPolynomial.X i) 1 (by simp) (by simp)] with x h
  simpa only [eval_X, map_one, div_one] using h.symm

end Q476.CurveEvaluation
