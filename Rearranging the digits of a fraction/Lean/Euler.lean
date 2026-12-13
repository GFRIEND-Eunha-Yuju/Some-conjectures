import Mathlib
namespace Israel

theorem euler_inverse {V E G : Type} [Fintype E] [Fintype V] [AddCommGroup G]
    (s t : E → V) (w : E → G) (o : V) (P : V → V → G → Prop)
    (nil : ∀ v, P v v 0) (one : ∀ e, P (s e) (t e) (w e))
    (trans : ∀ {x y z a b}, P x y a → P y z b → P x z (a+b))
    (conn : ∀ U : Set V, o ∈ U → (∀ e, s e ∈ U → t e ∈ U) → ∀ v, v ∈ U)
    (bal : ∀ f : V → ℤ, ∑ e, f (s e) = ∑ e, f (t e))
    (zero : ∑ e, w e = 0) : ∀ e, P (t e) (s e) (-w e) := by
  classical
  let dry := fun (R : Finset E) (v : V) => ∀ a ∈ R, s a ≠ v
  have solve : ∀ (S : Finset E) (x y : V),
      (∀ f : V → ℤ, (∑ e ∈ S, f (s e)) - (∑ e ∈ S, f (t e)) = f x - f y) →
      ∃ R ⊆ S, P x y (S.sum w - R.sum w) ∧
        (∀ f : V → ℤ, (∑ e ∈ R, f (s e)) - (∑ e ∈ R, f (t e)) = 0) ∧
        dry R x ∧ dry R y ∧ ∀ a ∈ S, a ∉ R → dry R (t a) := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro x y h
      by_cases hd : dry S x
      · have eq : x = y := by
          by_contra hn
          specialize h (fun v => if v = x then 1 else 0)
          rw [Finset.sum_eq_zero (fun i hi => if_neg (hd i hi)), if_pos rfl,
            if_neg (Ne.symm hn)] at h
          have hh : 0 ≤ ∑ i ∈ S, (if t i = x then (1 : ℤ) else 0) :=
            Finset.sum_nonneg fun i _ => by split <;> norm_num
          omega
        subst y
        exact ⟨S, le_rfl, by simpa using nil x, fun f => by simpa using h f,
          hd, hd, fun a ha hn => (hn ha).elim⟩
      unfold dry at hd
      push Not at hd
      obtain ⟨e, he, rfl⟩ := hd
      have lt := Finset.erase_ssubset he
      obtain ⟨R, hr, p, b, d, dy, allR⟩ := ih _ lt (t e) y (by
        intro f
        rw [Finset.sum_erase_eq_sub he, Finset.sum_erase_eq_sub he]
        linarith [h f])
      obtain ⟨T, ht, q, c, dx, _, allT⟩ := ih R (lt_of_le_of_lt hr lt) (s e) (s e)
        (fun f => by simpa using b f)
      have sub : T ⊆ S := fun _ ha => Finset.mem_of_mem_erase (hr (ht ha))
      have keep : ∀ v, dry R v → dry T v := fun _ hv a ha => hv a (ht ha)
      refine ⟨T, sub, ?_, c, dx, keep _ dy, ?_⟩
      · have pp := trans q (trans (one e) p)
        rw [Finset.sum_erase_eq_sub he] at pp
        convert pp using 1
        abel
      · intro a ha hnt
        by_cases ar : a ∈ R
        · exact allT a ar hnt
        by_cases ae : a = e
        · subst a; exact keep _ d
        exact keep _ (allR a (Finset.mem_erase.mpr ⟨ae, ha⟩) ar)
  intro e
  obtain ⟨R, hr, p, _, d, _, hall⟩ := solve (Finset.univ.erase e) (t e) (s e) (by
    intro f
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ e),
      Finset.sum_erase_eq_sub (Finset.mem_univ e), bal f]
    abel)
  let U : Set V := {v | dry R v}
  have cl : ∀ a, s a ∈ U → t a ∈ U := by
    intro a ha
    by_cases h : a = e
    · subst a; exact d
    exact hall a (Finset.mem_erase.mpr ⟨h, Finset.mem_univ a⟩)
      (fun aa => ha a aa rfl)
  have ho : o ∈ U := by
    by_contra no
    let f : V → ℤ := fun v => if v ∈ U then 1 else 0
    have rev : ∀ a, s a ∉ U → t a ∉ U := by
      intro a bad good
      have lt : (∑ i, f (s i)) < ∑ i, f (t i) := by
        apply Finset.sum_lt_sum
        · intro i _
          by_cases h : s i ∈ U
          · simp [f, h, cl i h]
          simp only [f, if_neg h]
          split <;> norm_num
        exact ⟨a, Finset.mem_univ a, by simp [f, bad, good]⟩
      exact (ne_of_lt lt) (bal f)
    exact conn Uᶜ no rev (t e) d
  have emp : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun i hi => conn U ho cl (s i) i hi rfl)
  rw [emp, Finset.sum_empty, sub_zero, Finset.sum_erase_eq_sub (Finset.mem_univ e),
    zero, zero_sub] at p
  exact p
end Israel
