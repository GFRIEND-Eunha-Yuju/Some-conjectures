import Q476.AlgoBaseChange
import Q476.CurveRationalGraph

/-! Evaluation away from finitely many exceptional points. The exceptional
set may depend on the function or operation. Each polynomial and each
constructible test uses only finitely many of these laws. -/

namespace Q476.CurveGenericValues

open Q476.Algo Filter MvPolynomial

structure Evaluation (K F X : Type*) [Field K] [Field F] [Algebra K F] where
  value : F → X → K
  const : ∀ c : K, ∀ᶠ x in cofinite, value (algebraMap K F c) x = c
  add : ∀ s t : F, ∀ᶠ x in cofinite, value (s + t) x = value s x + value t x
  mul : ∀ s t : F, ∀ᶠ x in cofinite, value (s * t) x = value s x * value t x

namespace Evaluation

variable {K F X : Type*} [Field K] [Field F] [Algebra K F] (E : Evaluation K F X)

theorem eventually_zero : ∀ᶠ x in cofinite, E.value 0 x = 0 := by
  simpa only [map_zero] using E.const 0

theorem eventually_one : ∀ᶠ x in cofinite, E.value 1 x = 1 := by
  simpa only [map_one] using E.const 1

private theorem eventually_mul_inv {t : F} (ht : t ≠ 0) :
    ∀ᶠ x in cofinite, E.value t x * E.value (t⁻¹) x = 1 := by
  filter_upwards [E.mul t (t⁻¹), E.eventually_one] with x hm ho
  rw [← hm, mul_inv_cancel₀ ht, ho]

theorem eventually_ne_zero {t : F} (ht : t ≠ 0) :
    ∀ᶠ x in cofinite, E.value t x ≠ 0 := by
  filter_upwards [E.eventually_mul_inv ht] with x h
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

theorem eventually_inv (t : F) : ∀ᶠ x in cofinite, E.value (t⁻¹) x = (E.value t x)⁻¹ := by
  by_cases ht : t = 0
  · filter_upwards [E.eventually_zero] with x hx
    rw [ht, inv_zero, hx, inv_zero]
  filter_upwards [E.eventually_mul_inv ht] with x h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem eventually_zero_iff (t : F) : ∀ᶠ x in cofinite, (t = 0 ↔ E.value t x = 0) := by
  by_cases ht : t = 0
  · subst t
    filter_upwards [E.eventually_zero] with x hx
    exact ⟨fun _ => hx, fun _ => rfl⟩
  filter_upwards [E.eventually_ne_zero ht] with x hx
  exact ⟨fun h => (ht h).elim, fun h => (hx h).elim⟩

private theorem constant_iff [Infinite X] {P : Prop} {Q : X → Prop}
    (agreement : ∀ᶠ x in cofinite, (P ↔ Q x)) :
    P ↔ ∀ᶠ x in cofinite, Q x := by
  constructor
  · exact fun h => agreement.mono fun _ hx => hx.mp h
  · intro h
    obtain ⟨x, hx, hq⟩ := (agreement.and h).exists
    exact hx.mpr hq

variable {σ : Type}

theorem eventually_eval (p : MvPolynomial σ K) (t : σ → F) (w : X → σ → K)
    (hw : ∀ i, ∀ᶠ x in cofinite, w x i = E.value (t i) x) :
    ∀ᶠ x in cofinite, eval (w x) p = E.value (aeval t p) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    filter_upwards [E.const c] with x h
    rw [eval_C, aeval_C, h]
  | add p q hp hq =>
    filter_upwards [hp, hq, E.add (aeval t p) (aeval t q)] with x hx hy ha
    rw [map_add, map_add, hx, hy, ha]
  | mul_X p i hp =>
    filter_upwards [hp, hw i, E.mul (aeval t p) (t i)] with x hx hi hm
    rw [map_mul, map_mul, eval_X, aeval_X, hx, hi, hm]

theorem eventually_eval_zero (p : MvPolynomial σ K) (t : σ → F) (w : X → σ → K)
    (hw : ∀ i, ∀ᶠ x in cofinite, w x i = E.value (t i) x) :
    ∀ᶠ x in cofinite, (aeval t p = 0 ↔ eval (w x) p = 0) := by
  filter_upwards [E.eventually_eval p t w hw, E.eventually_zero_iff (aeval t p)] with x hx hz
  rw [hx]
  exact hz

theorem eval_iff [Infinite X] (p : MvPolynomial σ K) (t : σ → F) (w : X → σ → K)
    (hw : ∀ i, ∀ᶠ x in cofinite, w x i = E.value (t i) x) :
    aeval t p = 0 ↔ ∀ᶠ x in cofinite, eval (w x) p = 0 :=
  constant_iff (E.eventually_eval_zero p t w hw)

private theorem eventuallyList {A : Type*} (l : List A) {P : A → X → Prop}
    (h : ∀ a, ∀ᶠ x in cofinite, P a x) : ∀ᶠ x in cofinite, ∀ a ∈ l, P a x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    filter_upwards [h a, ih] with x hx hxs
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact hx
    · exact hxs b hm

theorem eventually_clause_iff (c : Clause σ K) (t : σ → F) (w : X → σ → K)
    (hw : ∀ i, ∀ᶠ x in cofinite, w x i = E.value (t i) x) :
    ∀ᶠ x in cofinite, (GeometricSearch.HoldsOver c t ↔ Clause.Holds c (w x)) := by
  have atom (p : PolyExpr σ K) :
      ∀ᶠ x in cofinite, (aeval t p.toMv = 0 ↔ p.value (w x) = 0) := by
    simpa only [PolyExpr.value_eq_eval] using E.eventually_eval_zero p.toMv t w hw
  filter_upwards [eventuallyList c.zeros atom, eventuallyList c.nonzeros atom] with x hz hn
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun p hp => (hz p hp).mp (a p hp),
      fun p hp h => b p hp ((hn p hp).mpr h)⟩
  · rintro ⟨a, b⟩
    exact ⟨fun p hp => (hz p hp).mpr (a p hp),
      fun p hp h => b p hp ((hn p hp).mp h)⟩

/-- Both truth and falsity stabilize outside a finite set depending on D. -/
theorem eventually_iff (D : DNF σ K) (t : σ → F) (w : X → σ → K)
    (hw : ∀ i, ∀ᶠ x in cofinite, w x i = E.value (t i) x) :
    ∀ᶠ x in cofinite, (DNF.Holds (DNF.baseChange (algebraMap K F) D) t ↔ DNF.Holds D (w x)) := by
  filter_upwards [eventuallyList D (fun c => E.eventually_clause_iff c t w hw)] with x hx
  rw [DNF.holds_baseChange]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, (hx c hc).mp h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, (hx c hc).mpr h⟩

theorem holds_iff [Infinite X] (D : DNF σ K) (t : σ → F) (w : X → σ → K)
    (hw : ∀ i, ∀ᶠ x in cofinite, w x i = E.value (t i) x) :
    DNF.Holds (DNF.baseChange (algebraMap K F) D) t ↔ ∀ᶠ x in cofinite, DNF.Holds D (w x) :=
  constant_iff (E.eventually_iff D t w hw)

theorem rational {d : ℕ} (ν : X → NormalPoint K d) (a : Fin d → F)
    (gen : IntermediateField.adjoin K (Set.range a) = ⊤)
    (coords : ∀ i, ∀ᶠ x in cofinite, (ν x).val i = E.value (a i) x) (t : F) :
    CurveRationalGraph.Rational ν (E.value t) := by
  have ht : t ∈ IntermediateField.adjoin K (Set.range a) := by rw [gen]; exact trivial
  refine IntermediateField.adjoin_induction K
    (motive := fun s _ => CurveRationalGraph.Rational ν (E.value s)) ?_ ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨i, rfl⟩
    refine ⟨.var i, .const 1, ?_⟩
    filter_upwards [coords i] with x hx
    exact ⟨one_ne_zero, by simpa only [PolyExpr.value, div_one] using hx.symm⟩
  · intro c
    refine ⟨.const c, .const 1, ?_⟩
    filter_upwards [E.const c] with x hx
    exact ⟨one_ne_zero, by simpa only [PolyExpr.value, div_one] using hx⟩
  · rintro u v _ _ ⟨p, q, hp⟩ ⟨r, s, hr⟩
    refine ⟨.add (.mul p s) (.mul q r), .mul q s, ?_⟩
    filter_upwards [hp, hr, E.add u v] with x hx hy ha
    simp only [PolyExpr.value]
    refine ⟨mul_ne_zero hx.1 hy.1, ?_⟩
    rw [ha, hx.2, hy.2, div_add_div _ _ hx.1 hy.1]
  · rintro u _ ⟨p, q, hp⟩
    by_cases hu : u = 0
    · refine ⟨.const 0, .const 1, ?_⟩
      filter_upwards [E.eventually_zero] with x hx
      simp [hu, hx, PolyExpr.value]
    refine ⟨q, p, ?_⟩
    filter_upwards [hp, E.eventually_inv u, E.eventually_ne_zero hu] with x hx hi hn
    rw [hx.2] at hn
    refine ⟨fun h => hn (by rw [h, zero_div]), ?_⟩
    rw [hi, hx.2, inv_div]
  · rintro u v _ _ ⟨p, q, hp⟩ ⟨r, s, hr⟩
    refine ⟨.mul p r, .mul q s, ?_⟩
    filter_upwards [hp, hr, E.mul u v] with x hx hy hm
    simp only [PolyExpr.value]
    refine ⟨mul_ne_zero hx.1 hy.1, ?_⟩
    rw [hm, hx.2, hy.2, div_mul_div_comm]

end Evaluation
end Q476.CurveGenericValues
