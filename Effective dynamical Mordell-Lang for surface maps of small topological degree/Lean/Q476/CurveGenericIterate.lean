import Q476.CurveGenericValues

/-! The point returned by a chart can be represented by field elements
on any locus on which the input is represented, up to finite exceptions. -/

namespace Q476.CurveGenericValues.Evaluation

open Q476.Algo Filter MvPolynomial

variable {L F X : Type*} [Field L] [Field F] [Algebra L F] [DecidableEq L] {d : ℕ}
  (E : Evaluation L F X)

theorem chart_step (charts : List (Fin d → PolyExpr (Fin d) L))
    (w : X → NormalPoint L d) (D : X → Prop)
    (a : Fin d → F) (coords : ∀ᶠ x in cofinite, D x → ∀ i, (w x).val i = E.value (a i) x) :
    ∃ b : Fin d → F, ∀ᶠ x in cofinite, D x → ∀ Q : NormalPoint L d,
      projectiveStep charts (w x) = some Q → ∀ i, Q.val i = E.value (b i) x := by
  classical
  induction charts with
  | nil =>
    refine ⟨a, Eventually.of_forall fun x _ Q h => ?_⟩
    change none = some Q at h
    contradiction
  | cons c cs ih =>
    let b := fun i => aeval a (c i).toMv
    let z := fun x i => if D x then (w x).val i else E.value (a i) x
    have hz (i) : ∀ᶠ x in cofinite, z x i = E.value (a i) x := by
      filter_upwards [coords] with x hx
      by_cases h : D x <;> simp [z, h, hx]
    have values : ∀ᶠ x in cofinite, D x → ∀ i,
        chartValue c (w x).val i = E.value (b i) x ∧
        (b i = 0 ↔ chartValue c (w x).val i = 0) := by
      have poly (i) := E.eventually_eval (c i).toMv a z hz
      filter_upwards [eventually_all.mpr poly,
        eventually_all.mpr (fun i => E.eventually_zero_iff (b i))] with x he h0
      intro h i
      have eq : chartValue c (w x).val i = E.value (b i) x := by
        change (c i).value (w x).val = _
        rw [PolyExpr.value_eq_eval]
        simpa only [z, ite_eq_left h] using he i
      exact ⟨eq, by rw [eq]; exact h0 i⟩
    by_cases hb : b = 0
    · obtain ⟨t, ht⟩ := ih
      refine ⟨t, ?_⟩
      filter_upwards [ht, values] with x hx hv
      intro h Q run
      have zero : chartValue c (w x).val = 0 :=
        funext fun i => (hv h i).2.mp (congrFun hb i)
      rw [projectiveStep_cons, dite_eq_left zero] at run
      exact hx h Q run
    let k := pivot (⟨b,hb⟩ : {v : Fin d → F // v ≠ 0})
    have nz : b k ≠ 0 := pivot_ne_zero ⟨b,hb⟩
    refine ⟨fun i => b i * (b k)⁻¹, ?_⟩
    filter_upwards [values, E.eventually_inv (b k),
      eventually_all.mpr (fun i => E.mul (b i) ((b k)⁻¹))] with x hx hi hm
    intro h Q run i
    have nonzero : chartValue c (w x).val k ≠ 0 := mt (hx h k).2.mpr nz
    have live : chartValue c (w x).val ≠ 0 := fun e => nonzero (congrFun e k)
    let t := (⟨chartValue c (w x).val,live⟩ : {v : Fin d → L // v ≠ 0})
    have index : pivot t = k := by
      apply le_antisymm (pivot_le t k nonzero)
      exact pivot_le ⟨b,hb⟩ _ (mt (hx h _).2.mp (pivot_ne_zero t))
    rw [projectiveStep_cons, dite_eq_right live] at run
    rw [← Option.some.inj run]
    change chartValue c (w x).val i / chartValue c (w x).val (pivot t) = _
    rw [index, (hx h i).1, (hx h k).1, div_eq_mul_inv, hm i, hi]

theorem chart_iterate (charts : List (Fin d → PolyExpr (Fin d) L))
    (w : X → NormalPoint L d) (a : Fin d → F)
    (coords : ∀ i, ∀ᶠ x in cofinite, (w x).val i = E.value (a i) x) (n : ℕ) :
    ∃ b : Fin d → F, ∀ᶠ x in cofinite, ∀ Q : NormalPoint L d,
      partialIterate (projectiveStep charts) n (w x) = some Q →
        ∀ i, Q.val i = E.value (b i) x := by
  induction n with
  | zero =>
    refine ⟨a, ?_⟩
    filter_upwards [eventually_all.mpr coords] with x hx
    intro Q h
    rw [← Option.some.inj (show some (w x) = some Q from h)]
    exact hx
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    let p := fun x => partialIterate (projectiveStep charts) n (w x)
    let u := fun x => (p x).getD (w x)
    have hu : ∀ᶠ x in cofinite, p x = some (u x) →
        ∀ i, (u x).val i = E.value (b i) x := by
      filter_upwards [hb] with x hx
      exact hx _
    obtain ⟨c,hc⟩ := E.chart_step charts u (fun x => p x = some (u x)) b hu
    refine ⟨c, ?_⟩
    filter_upwards [hc] with x hx
    intro Q h
    obtain ⟨R, start, last⟩ := partialIterate_prefix _ _ Q n 1 h
    rw [partialIterate_one] at last
    have eq : u x = R := by
      unfold u p
      rw [start]
      rfl
    exact hx (by rw [eq]; exact start) Q (by rw [eq]; exact last)

end Q476.CurveGenericValues.Evaluation
