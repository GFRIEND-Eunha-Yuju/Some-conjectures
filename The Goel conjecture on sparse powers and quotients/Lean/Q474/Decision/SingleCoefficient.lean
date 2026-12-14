import Q474.Decision.GeneralProgressions

/-! One designated denominator coefficient survives every merge if
its base has no torsion ratio with any other base. -/
namespace Q474.Decision.FieldCode
open Q474.Arithmetic Q474.Arithmetic.StackField OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain

variable {K : Type} [Field K]

theorem insertTerm_new (L : List (K × Polynomial K)) (z : K × Polynomial K)
    (h : z.1 ∉ L.map Prod.fst) : z ∈ insertTerm z L := by
  induction L with
  | nil => simp [insertTerm]
  | cons t L ih =>
    rw [List.map_cons,List.mem_cons,not_or] at h
    rw [insertTerm, ite_eq_right (Ne.symm h.1)]
    exact List.mem_cons_of_mem _ (ih h.2)

theorem insertTerm_keep (L : List (K × Polynomial K)) (z a : K × Polynomial K)
    (hz : z ∈ L) (h : z.1 ≠ a.1) : z ∈ insertTerm a L := by
  induction L with
  | nil => exact (List.not_mem_nil hz).elim
  | cons t L ih =>
    rw [insertTerm]
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [ite_eq_right h]
      exact List.mem_cons_self
    split
    · exact List.mem_cons_of_mem _ hz
    · exact List.mem_cons_of_mem _ (ih hz)

theorem merge_once_keep (L : List (K × Polynomial K)) (hd : (L.map Prod.fst).Nodup)
    (z : K × Polynomial K) (hz : z ∈ L) : z ∈ mergeProgression L 1 0 := by
  induction L with
  | nil => exact (List.not_mem_nil hz).elim
  | cons t L ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    rw [mergeProgression_cons, show progressionTerm t 1 0 = t by simp [progressionTerm]]
    rcases List.mem_cons.mp hz with rfl | hz
    · apply insertTerm_new
      intro he
      obtain ⟨x,hx,h⟩ := (mergeProgression_root_iff _ _ _ _).mp he
      rw [pow_one] at h
      exact hd.1 (List.mem_map.mpr ⟨x,hx,h.symm⟩)
    · exact insertTerm_keep _ _ _ (ih hd.2 hz)
        (fun he => hd.1 (List.mem_map.mpr ⟨z,hz,he⟩))

variable [NumberField K]

theorem distinguished_term (z : K × Polynomial K) (G : List (K × Polynomial K))
    (hz : z.1 ≠ 0) (hc : z.2 ≠ 0) (hs : ∀ t ∈ G, ¬ IsOfFinOrder (t.1 / z.1))
    (r : ℕ) :
    progressionTerm z (torsionStep (Module.finrank ℚ K) 1) r ∈ clearedTerms (z :: G) 1 r := by
  classical
  let w := torsionStep (Module.finrank ℚ K) 1
  have hw : 0 < w := torsionStep_pos _ one_pos
  have hn : (progressionTerm z w r).2 ≠ 0 := by
    intro he
    apply hc
    have hinj : Function.Injective (fun m : ℕ => ((w * m + r : ℕ) : K)) := by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_left hw (Nat.add_right_cancel (Nat.cast_injective (R := K) hij))
    apply z.2.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨m,rfl⟩
    have he' := polynomial_exponential_progression z.2 z.1 w m r
    change _ = (progressionTerm z w r).2.eval (m : K) * _ at he'
    rw [he,Polynomial.eval_zero,zero_mul] at he'
    exact (mul_eq_zero.mp he').resolve_right (pow_ne_zero _ hz)
  unfold clearedTerms reducedTerms
  rw [List.mem_filter]
  refine ⟨merge_once_keep _ (mergeProgression_nodup _ _ _) _ ?_,
    decide_eq_true ⟨pow_ne_zero w hz,hn⟩⟩
  rw [mergeProgression_cons]
  apply insertTerm_new
  intro hm
  obtain ⟨t,ht,he⟩ := (mergeProgression_root_iff _ _ _ _).mp hm
  apply hs t ht
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨w,hw,?_⟩
  change z.1 ^ w = t.1 ^ w at he
  rw [div_pow,← he,div_self (pow_ne_zero _ hz)]

theorem distinguished_quotient (S : Set (FinPlace K)) (hS : S.Finite)
    (F G : List (K × Polynomial K)) (z : K × Polynomial K)
    (hF : ∀ t ∈ F, t.1 ≠ 0) (hG : ∀ t ∈ G, t.1 ≠ 0)
    (hz : z.1 ≠ 0) (hc : z.2 ≠ 0) (hs : ∀ t ∈ G, ¬ IsOfFinOrder (t.1 / z.1)) :
    let w := torsionStep (Module.finrank ℚ K) 1
    ∃ N : ℕ, ∀ n ≥ N, evalTermList (z :: G) n ≠ 0 →
      evalTermList F n / evalTermList (z :: G) n ∈ S.integer K →
      ∃ L : List (K × Polynomial K), (∀ x ∈ L, x.1 ≠ 0 ∧ x.2.natDegree ≤ termDegree F) ∧
        ∀ m : ℕ, z.2.eval ((w * m + n % w : ℕ) : K) * evalTermList F (w * m + n % w) =
          evalTermList (z :: G) (w * m + n % w) * evalTermList L m := by
  let w := torsionStep (Module.finrank ℚ K) 1
  have hw : 0 < w := torsionStep_pos _ one_pos
  obtain ⟨M,_,h⟩ := general_progressions S hS F (z :: G) hF
    (List.forall_mem_cons.mpr ⟨hz,hG⟩)
  refine ⟨w * M,fun n hn hden hhit => ?_⟩
  have he : w * (n / w) + n % w = n := (Nat.add_comm _ _).trans (Nat.mod_add_div n w)
  rcases h (n % w) (Nat.mod_lt n hw) with hzero | ⟨_,⟨_,hneg⟩ | hpos⟩
  · have hx := hzero (n / w)
    rw [he] at hx
    exact (hden hx).elim
  · have hx := hneg (n / w)
    rw [he] at hx
    exact ((hx hden hhit).not_ge ((Nat.le_div_iff_mul_le hw).mpr
      ((Nat.mul_comm M w).le.trans hn))).elim
  obtain ⟨L,hL,hEq⟩ := hpos _ (distinguished_term z G hz hc hs (n % w))
  refine ⟨scalarTerms (Polynomial.C (z.1 ^ (n % w))⁻¹) L,?_,fun m => ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    refine ⟨(hL y hy).1, Polynomial.natDegree_mul_le.trans ?_⟩
    rw [Polynomial.natDegree_C, zero_add]
    exact (hL y hy).2
  rw [scalarTerms_eval,Polynomial.eval_C,polynomial_eval_progression,
    mul_left_comm (evalTermList (z :: G) _),
    ← hEq m]
  simp only [progressionTerm, Polynomial.eval_mul, Polynomial.eval_C]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul]

end Q474.Decision.FieldCode
