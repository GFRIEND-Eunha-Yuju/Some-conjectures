import Q474.Counter.EffectiveIdentity
import Q474.Counter.ContactChart

/-! A primitive projective vector has a unit coordinate. After normalizing
that coordinate to one, all source and target coordinates are integral. -/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open Q474.Decision
open scoped Classical NumberField
namespace Q474.Counter

variable {K : Type} [Field K] {m n : ℕ}

def ChartZeros (j : Fin m) (ps : List (MvPolynomial (Fin n ⊕ Fin m) K))
    (qs : List (MvPolynomial (Fin m) K)) (f : MvPolynomial (Fin n) K) : Prop :=
  ∀ (F : Type) [Field F] (e : K →+* F) (t : Fin n → F) (w : Fin m → F), w j = 1 →
    (∀ p ∈ ps, p.eval₂ e (Sum.elim t w) = 0) →
    (∀ q ∈ qs, q.eval₂ e w = 0) → f.eval₂ e t = 0

noncomputable def chartSystem (j : Fin m) (ps : List (MvPolynomial (Fin n ⊕ Fin m) K))
    (qs : List (MvPolynomial (Fin m) K)) : List (MvPolynomial (Fin n ⊕ Fin m) K) :=
  (MvPolynomial.X (Sum.inr j) - 1) :: (ps ++ qs.map (MvPolynomial.rename Sum.inr))

def ChartBound (D : ℕ) (j : Fin m) (ps : List (MvPolynomial (Fin n ⊕ Fin m) K))
    (qs : List (MvPolynomial (Fin m) K)) (f : MvPolynomial (Fin n) K) : Prop :=
  0 < D ∧ ∀ (L : Type) [Field L] [NumberField L] (e : K →+* L) (v : FinPlace L),
    v.valuation L (D : L) = 1 →
    (∀ q ∈ qs, ∀ d, v.valuation L (e (q.coeff d)) ≤ 1) ∧
    ∀ (t : Fin n → L) (w : Fin m → L), (∀ i, v.valuation L (t i) ≤ 1) →
      (∀ i, v.valuation L (w i) ≤ 1) → w j = 1 →
      (∀ p ∈ ps, p.eval₂ e (Sum.elim t w) = 0) →
      (∀ q ∈ qs, v.valuation L (q.eval₂ e w) < 1) → v.valuation L (f.eval₂ e t) < 1

theorem chart_vanishes {j : Fin m} {ps : List (MvPolynomial (Fin n ⊕ Fin m) K)}
    {qs : List (MvPolynomial (Fin m) K)} {f : MvPolynomial (Fin n) K}
    (h : ChartZeros j ps qs f) :
    VanishesOn (chartSystem j ps qs) (MvPolynomial.rename Sum.inl f) := by
  intro F _ e u hu
  rw [MvPolynomial.eval₂_rename]
  refine h F e (u ∘ Sum.inl) (u ∘ Sum.inr) ?_ ?_ ?_
  · have he := hu _ List.mem_cons_self
    simpa only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one,
      sub_eq_zero, Function.comp_apply] using he
  · intro p hp
    have he : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
      funext i
      cases i <;> rfl
    rw [he]
    exact hu _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
  · intro q hq
    rw [← MvPolynomial.eval₂_rename]
    exact hu _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨q,hq,rfl⟩)))

theorem chartBound_of_reduction {j : Fin m} {ps : List (MvPolynomial (Fin n ⊕ Fin m) K)}
    {qs : List (MvPolynomial (Fin m) K)} {f : MvPolynomial (Fin n) K} {D E : ℕ}
    (h : ControlsReduction D (chartSystem j ps qs) (MvPolynomial.rename Sum.inl f))
    (hc : ClearsPolys E qs) : ChartBound (D * E) j ps qs f := by
  refine ⟨Nat.mul_pos h.1 hc.1,?_⟩
  intro L _ _ e v hv
  obtain ⟨hD,hE⟩ := product_guard v D E hv
  refine ⟨hc.2 L e v hE,?_⟩
  intro t w ht hw hj hp hq
  have hu (i) : v.valuation L (Sum.elim t w i) ≤ 1 := by
    cases i with
    | inl i => exact ht i
    | inr i => exact hw i
  have hb := h.2 L e v hD _ hu
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_inl] at hb
  apply hb
  intro p hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp [MvPolynomial.eval₂_sub, hj]
  rcases List.mem_append.mp hmem with hmem | hmem
  · rw [hp _ hmem,map_zero]
    exact zero_lt_one
  obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hmem
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_inr]
  exact hq q hq'

set_option maxHeartbeats 1400000 in
theorem effective_chartBound :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (n m : ℕ) (j : Fin m)
        (ps : List (MvPolynomial (Fin n ⊕ Fin m) K))
        (qs : List (MvPolynomial (Fin m) K)) (f : MvPolynomial (Fin n) K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : ChartZeros j ps qs f),
      FIND D : ℕ, ChartBound D j ps qs f) := by
  eff_intro' K a rel n m j ps qs f hgen ha hr h
  eff_have : getE (chartSystem j ps qs)
  · unfold chartSystem
    eff
  eff_obtain D hD := effective_reduction (Fin n ⊕ Fin m) K a rel (chartSystem j ps qs)
    (MvPolynomial.rename Sum.inl f) hgen ha hr (chart_vanishes h)
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_obtain E hE := effective_clearPolys (Fin m) K a rel qs hgen ha hr
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use D * E
  · eff
  exact chartBound_of_reduction hD hE

end Q474.Counter
