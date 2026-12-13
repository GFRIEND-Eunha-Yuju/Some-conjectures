import Digits
open Filter Topology
namespace Smith

private abbrev V := Fin 14 → ZMod 14

private noncomputable def evalPhase (a x : V) : ℂ :=
  ZMod.stdAddChar (∑ i, a i * x i)

private theorem sum_phase (x : V) :
    (∑ a : V, evalPhase a x) = if x = 0 then (14 : ℂ)^14 else 0 := by
  classical
  split_ifs with h
  · subst x
    simp [evalPhase, ZMod.card]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! q
      exact h (funext q)
    have hi' : ZMod.stdAddChar (x i) ≠ 1 := by
      intro he
      apply hi
      apply ZMod.injective_stdAddChar
      simpa using he
    let e : V := fun j => if i = j then 1 else 0
    have hh : (∑ a : V, evalPhase a x) = ZMod.stdAddChar (x i) * ∑ a : V, evalPhase a x := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (-e)) _ _ ?_
      intro a
      change evalPhase a x = ZMod.stdAddChar (x i) * evalPhase (-e + a) x
      have hs : (∑ j, (-e + a) j * x j) = -(x i) + ∑ j, a j * x j := by
        simp [e, add_mul, Finset.sum_add_distrib, ite_mul]
      unfold evalPhase
      rw [hs, ← AddChar.map_add_eq_mul, add_neg_cancel_left]
    exact (mul_eq_zero.mp (show (ZMod.stdAddChar (x i) - 1) * (∑ a : V, evalPhase a x) = 0 by
      rw [sub_mul, one_mul, ← hh, sub_self])).resolve_left (sub_ne_zero.mpr hi')

private theorem indicator_phase (x v : V) :
    (if x = v then (1 : ℂ) else 0) =
    ((14 : ℂ)^14)⁻¹ * ∑ a : V, evalPhase a (-v) * evalPhase a x := by
  have hp (a : V) : evalPhase a (-v) * evalPhase a x = evalPhase a (x-v) := by
    unfold evalPhase
    rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
    simp [mul_add, sub_eq_neg_add]
  simp_rw [hp]
  simp only [sum_phase, sub_eq_zero]
  split <;> simp

private theorem phase_limit
    (f : ℕ → ℕ → V) (N : ℕ → ℕ) (pos : ∀ k, 0 < N k)
    (v : V)
    (vanish : ∀ a : V, a ≠ 0 → Tendsto (fun k : ℕ =>
       ((N k : ℂ)⁻¹ * ∑ m ∈ Finset.range (N k), evalPhase a (f k m))) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (((Finset.range (N k)).filter (fun m => f k m = v)).card : ℝ)
      / (N k : ℝ)) atTop (𝓝 ((1:ℝ)/14^14)) := by
  classical
  have ha (a : V) : Tendsto (fun k : ℕ =>
       evalPhase a (-v) * ((N k : ℂ)⁻¹ * ∑ m ∈ Finset.range (N k), evalPhase a (f k m)))
       atTop (𝓝 (if a = 0 then (1:ℂ) else 0)) := by
    by_cases h : a = 0
    · subst a
      have hn (k : ℕ) : (N k : ℂ) ≠ 0 := by exact_mod_cast (pos k).ne'
      simp [evalPhase, hn]
    · simpa [h] using (vanish a h).const_mul (evalPhase a (-v))
  have h' := (tendsto_finsetSum Finset.univ (fun a _ => ha a)).const_mul ((14:ℂ)^14)⁻¹
  have identity (k : ℕ) :
      ((14 : ℂ)^14)⁻¹ * (∑ a : V, evalPhase a (-v) *
       ((N k : ℂ)⁻¹ * ∑ m ∈ Finset.range (N k), evalPhase a (f k m))) =
      (((Finset.range (N k)).filter (fun m => f k m = v)).card : ℂ) / (N k : ℂ) := by
    have cnt : (((Finset.range (N k)).filter (fun m => f k m = v)).card : ℂ) =
       ∑ m ∈ Finset.range (N k), if f k m = v then (1 : ℂ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [cnt, div_eq_mul_inv]
    simp_rw [indicator_phase, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hc : Tendsto (fun k : ℕ =>
      (((Finset.range (N k)).filter (fun m => f k m = v)).card : ℂ) / (N k : ℂ))
      atTop (𝓝 ((1:ℂ)/14^14)) := by
    simp only [identity, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] at h'
    simpa [one_div] using h'
  have hreal := (Complex.continuous_re.tendsto _).comp hc
  simpa only [Function.comp_def, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
    Complex.ofReal_re] using hreal

set_option linter.unusedVariables false in
theorem joint_of_vanish (D : ℕ) (hD : D = 1 ∨ D = 27) (t : Fin 14 → ℕ)
    (ht : ∀ i, (t i).Prime) (hlt : ∀ i, 5 < t i) (hi : Function.Injective t)
    (v : Fin 14 → ℕ) (hv : ∀ i, v i < 14)
    (vanish : ∀ a : Fin 14 → ZMod 14, a ≠ 0 → Filter.Tendsto (fun k : ℕ =>
      (((10^(10000*k) : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (10^(10000*k)),
      ZMod.stdAddChar (∑ i, a i * (S (D * t i ^ 2 * (101^k * m)^2) : ZMod 14))))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ => (((Finset.range (10^(10000*k))).filter
      (fun m => ∀ i, S (D * t i ^ 2 * (101^k * m)^2) % 14 = v i)).card : ℝ) /
      ((10:ℝ)^(10000*k))) Filter.atTop (nhds ((1:ℝ)/14^14)) := by
  let f : ℕ → ℕ → V := fun k m i => S (D * t i ^ 2 * (101^k * m)^2)
  have hh (k m : ℕ) : f k m = (fun i => (v i : ZMod 14)) ↔
        ∀ i, S (D * t i ^ 2 * (101^k * m)^2) % 14 = v i := by
    rw [funext_iff]
    exact forall_congr' fun i => by
      simp only [f, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (hv i)]
  simpa only [hh, Nat.cast_pow, Nat.cast_ofNat] using
    phase_limit f (fun k => 10^(10000*k)) (by intro k; positivity) (fun i => v i) vanish

end Smith



