import Q474.Decision.Rational
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Lemmas

/-! S-integrality in ℚ from arbitrary signed triples. Repetitions and
nonprime entries in the finite input list of places have no effect. -/
namespace Q474.Decision.Rational

private theorem dvd_primrec : PrimrecRel (fun a b : ℕ => a ∣ b) := by
  change PrimrecPred (fun p : ℕ × ℕ => p.1 ∣ p.2)
  have h : PrimrecPred (fun p : ℕ × ℕ => p.2 % p.1 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)
  exact h.of_eq fun _ => Nat.dvd_iff_mod_eq_zero.symm

theorem prime_primrec : PrimrecPred Nat.Prime := by
  have ht : PrimrecRel (fun d n : ℕ => ¬d ∣ n ∨ d = 1) := by
    change PrimrecPred (fun p : ℕ × ℕ => ¬p.1 ∣ p.2 ∨ p.1 = 1)
    exact (dvd_primrec.comp Primrec.fst Primrec.snd).not.or
      (Primrec.eq.comp Primrec.fst (Primrec.const 1))
  have h : PrimrecPred (fun n : ℕ => 2 ≤ n ∧ ∀ d < n, ¬d ∣ n ∨ d = 1) :=
    (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
      (ht.forall_lt.comp Primrec.id Primrec.id)
  exact h.of_eq fun n => by rw [Nat.prime_def_lt]; simp only [imp_iff_not_or]

private theorem common_primrec :
    PrimrecRel (fun (z : ℕ × ℕ) (d : ℕ) => d ∣ z.1 ∧ d ∣ z.2) := by
  change PrimrecPred (fun p : (ℕ × ℕ) × ℕ => p.2 ∣ p.1.1 ∧ p.2 ∣ p.1.2)
  exact (dvd_primrec.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).and
    (dvd_primrec.comp Primrec.snd (Primrec.snd.comp Primrec.fst))

theorem gcd_primrec : Primrec₂ Nat.gcd := by
  apply Primrec₂.mk
  refine (Primrec.nat_findGreatest (Primrec.nat_add.comp Primrec.fst Primrec.snd)
    common_primrec).of_eq ?_
  rintro ⟨m, n⟩
  change Nat.findGreatest (fun d => d ∣ m ∧ d ∣ n) (m + n) = Nat.gcd m n
  by_cases h : m + n = 0
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    simp [hm, hn]
  have hp := Nat.pos_of_ne_zero h
  have h₁ := Nat.gcd_dvd_left m n
  have h₂ := Nat.gcd_dvd_right m n
  have hg := Nat.pos_of_dvd_of_pos (Nat.dvd_add h₁ h₂) hp
  refine Nat.findGreatest_eq_iff.mpr ⟨Nat.le_of_dvd hp (Nat.dvd_add h₁ h₂), fun _ => ⟨h₁, h₂⟩, ?_⟩
  intro d hd _ hs
  exact Nat.not_le_of_gt hd (Nat.le_of_dvd hg (Nat.dvd_gcd hs.1 hs.2))

def reducedDen (a : Code) : ℕ :=
  den a / Nat.gcd ((a.1 - a.2.1) + (a.2.1 - a.1)) (den a)

theorem reducedDen_primrec : Primrec reducedDen := by
  have hp : Primrec (fun a : Code => a.1) := Primrec.fst
  have hn : Primrec (fun a : Code => a.2.1) := Primrec.fst.comp Primrec.snd
  exact Primrec.nat_div.comp den_primrec (gcd_primrec.comp
    (Primrec.nat_add.comp (Primrec.nat_sub.comp hp hn) (Primrec.nat_sub.comp hn hp))
    den_primrec)

theorem reducedDen_eq (a : Code) : reducedDen a = (decode a).den := by
  have h : decode a = (((a.1 : ℤ) - a.2.1 : ℤ) : ℚ) * (den a : ℚ)⁻¹ := by
    rw [decode, div_eq_mul_inv, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have ha : ((a.1 : ℤ) - a.2.1).natAbs = (a.1 - a.2.1) + (a.2.1 - a.1) := by omega
  rw [h, Rat.mul_den, Rat.num_intCast, Rat.den_intCast, Rat.inv_natCast_num_of_pos (den_pos a),
    Rat.inv_natCast_den_of_pos (den_pos a), mul_one, one_mul, ha, reducedDen]

private theorem support_primrec :
    PrimrecRel (fun (p : ℕ) (z : List ℕ × ℕ) => ¬Nat.Prime p ∨ ¬p ∣ z.2 ∨ p ∈ z.1) := by
  have hm : PrimrecRel (fun (s : List ℕ) (p : ℕ) => p ∈ s) := by
    have he : PrimrecRel (@Eq ℕ) := Primrec.eq
    exact he.exists_mem_list.of_eq fun s p => by simp
  change PrimrecPred (fun z : ℕ × (List ℕ × ℕ) =>
    ¬Nat.Prime z.1 ∨ ¬z.1 ∣ z.2.2 ∨ z.1 ∈ z.2.1)
  exact (prime_primrec.comp Primrec.fst).not.or
    ((dvd_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).not.or
      (hm.comp (Primrec.fst.comp Primrec.snd) Primrec.fst))

def integralTest (S : List ℕ) (a : Code) : Bool :=
  decide (∀ p < reducedDen a + 1, ¬Nat.Prime p ∨ ¬p ∣ reducedDen a ∨ p ∈ S)

theorem integralTest_primrec : Primrec₂ integralTest := by
  have hd : Primrec (fun z : List ℕ × Code => reducedDen z.2) :=
    reducedDen_primrec.comp Primrec.snd
  have hz : Primrec (fun z : List ℕ × Code => (z.1, reducedDen z.2)) :=
    Primrec.fst.pair hd
  have he := support_primrec.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.nat_add.comp hd (Primrec.const 1))) hz
  have hp : PrimrecPred (fun z : List ℕ × Code =>
      ∀ p < reducedDen z.2 + 1, ¬Nat.Prime p ∨ ¬p ∣ reducedDen z.2 ∨ p ∈ z.1) :=
    he.of_eq fun _ => by simp only [List.mem_range]
  exact Primrec₂.mk (PrimrecPred.decide hp)

theorem integralTest_iff (S : List ℕ) (a : Code) :
    integralTest S a = true ↔ ∀ p : ℕ, Nat.Prime p → p ∣ (decode a).den → p ∈ S := by
  rw [integralTest, decide_eq_true_eq]
  simp only [reducedDen_eq]
  constructor
  · intro h p hp hd
    have hb := Nat.le_of_dvd (Nat.pos_of_ne_zero (decode a).den_ne_zero) hd
    exact ((h p (Nat.lt_succ_of_le hb)).resolve_left (not_not.mpr hp)).resolve_left
      (not_not.mpr hd)
  · intro h p _
    exact or_iff_not_imp_left.mpr fun hp =>
      or_iff_not_imp_left.mpr fun hd => h p (not_not.mp hp) (not_not.mp hd)

end Q474.Decision.Rational
