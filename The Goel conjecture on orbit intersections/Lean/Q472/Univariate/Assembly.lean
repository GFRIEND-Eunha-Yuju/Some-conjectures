import Q472.Univariate.Search
import Q472.Univariate.Closure

/-!
Existence of uniform arithmetic data for the finite search. This module
keeps the minimal-sum height estimate explicit. Numerical enclosures are
supplied to the executable search separately.
-/

namespace Q472.Univariate.Assembly

open Search

variable {K : Type*} [Field K] [DecidableEq K] [_root_.NumberField K]

def MinimalInput (K : Type*) [Field K] [_root_.NumberField K] : Prop :=
  ∀ (s : Finset Kˣ) (p : Kˣ → Polynomial K) (E : ℕ),
    (∀ u ∈ s, ∀ n : ℕ, (p u).eval (n : K) = 0 → n ≤ E) →
    ∃ C, Bound.MinimalHeightBound s p E C

theorem enlarge {x : Series K} {b d E L C E' L' C' : ℕ}
    (h : x.Estimates b d E L C) (he : E ≤ E') (hl : L ≤ L') (hc : C ≤ C') :
    x.Estimates b d E' L' C' := by
  refine ⟨h.clears, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨P, f, hf, hP, hm⟩ := h.roots u hu
    exact ⟨P, f, hf, hP, hm.trans he⟩
  · obtain ⟨q, hq, hs⟩ := h.slopes
    exact ⟨q, hq.trans hl, hs⟩
  · intro n hn t ht hz hmin u hu v hv hne
    refine (h.height n (lt_of_le_of_lt he hn) t ht hz hmin u hu v hv hne).trans ?_
    have hlog : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

omit [DecidableEq K] [_root_.NumberField K] in
theorem series_of_exp {v : ℕ → K} (h : Closure.IsExp v) :
    ∃ x : Series K, ∀ n, v n = x.value n := by
  obtain ⟨ι, f, a, p, hp⟩ := h
  exact ⟨⟨ι, @Finset.univ ι f, a, p⟩, hp⟩

theorem estimates (hmin : MinimalInput K)
    (hproj : ∀ p : Polynomial K, p ≠ 0 →
      ∃ (P : Polynomial ℤ) (f : K →+ ℚ), (∀ j, f (p.coeff j) = (P.coeff j : ℚ)) ∧ P ≠ 0)
    (x : Series K) (b d : ℕ) (hd : Period.Clears x.s x.a d) :
    ∃ E L C, x.Estimates b d E L C := by
  classical
  have hr (u : ↥(x.support b d)) := hproj (x.poly b d u.val)
    (Regroup.coeff_ne_zero_of_mem x.s x.a x.p b d u.property)
  choose P f hP using hr
  let E := Finset.univ.sup (fun u => (P u).trailingCoeff.natAbs)
  have he (u : ↥(x.support b d)) : (P u).trailingCoeff.natAbs ≤ E :=
    Finset.le_sup (f := fun v => (P v).trailingCoeff.natAbs) (Finset.mem_univ u)
  have hroot (u : Kˣ) (hu : u ∈ x.support b d) (n : ℕ)
      (hn : (x.poly b d u).eval (n : K) = 0) : n ≤ E := by
    exact (Exceptions.natRoot_le_trailingCoeff (x.poly b d u) (P ⟨u,hu⟩) (f ⟨u,hu⟩)
      (hP ⟨u,hu⟩).1 (hP ⟨u,hu⟩).2 hn).trans (he ⟨u,hu⟩)
  obtain ⟨C, hc⟩ := hmin (x.support b d) (x.poly b d) E hroot
  have hrat (u v : Kˣ) : ∃ q : ℚ, ¬ IsOfFinOrder (u / v) →
      0 < q ∧ (q : ℝ) < Q472.Height.NumberField.height (u / v) := by
    by_cases h : IsOfFinOrder (u / v)
    · exact ⟨0, fun e => (e h).elim⟩
    obtain ⟨q, hp, hlt, _⟩ := Q472.Height.NumberField.positive_rational_slope (u / v) h
    exact ⟨q, fun _ => ⟨hp, hlt⟩⟩
  choose q hq using hrat
  refine ⟨E, Slopes.multiplier (x.support b d) q, C, hd, ?_, ?_, hc⟩
  · intro u hu
    exact ⟨P ⟨u,hu⟩, f ⟨u,hu⟩, (hP ⟨u,hu⟩).1, (hP ⟨u,hu⟩).2, he ⟨u,hu⟩⟩
  · exact ⟨q, le_rfl, fun u _ v _ => hq u v⟩

end Q472.Univariate.Assembly
