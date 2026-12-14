import Q474.Decision.RoundedRelation
import Q474.Decision.FieldDecide

namespace Q474.Decision.FieldCode

def appendPower (B : ℕ) (s : List ℕ × Code) (p : Code) : List ℕ × Code :=
  (s.1.tail, binary 4 s.2 (binary 5 (power p (s.1.getD 0 0)) (power p B)))

def wordCode (B : ℕ) (ps : List Code) (js : List ℕ) : Code :=
  (ps.foldl (appendPower B) (js, [1])).2

theorem wordCode_primrec :
    Primrec₂ (fun (z : ℕ × List Code) js => wordCode z.1 z.2 js) := by
  have hs : Primrec₂ (fun (z : (ℕ × List Code) × List ℕ) (t : (List ℕ × Code) × Code) =>
      appendPower z.1.1 t.1 t.2) := by
    have hj : Primrec (fun z : ((ℕ × List Code) × List ℕ) × (List ℕ × Code) × Code =>
        z.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hp : Primrec (fun z : ((ℕ × List Code) × List ℕ) × (List ℕ × Code) × Code =>
        z.2.2) := Primrec.snd.comp Primrec.snd
    have hu := power_primrec.comp hp ((Primrec.list_getD 0).comp hj (Primrec.const 0))
    have hv := power_primrec.comp hp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    exact Primrec₂.mk ((Primrec.list_tail.comp hj).pair ((binary_primrec 4).comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) ((binary_primrec 5).comp hu hv)))
  have h := Primrec.list_foldl (Primrec.snd.comp Primrec.fst)
    (Primrec.snd.pair (Primrec.const [1])) hs
  exact Primrec₂.mk (Primrec.snd.comp h)

def wordTest (rel : List Rational.Code) (B : ℕ) (ps : List Code) (js : List ℕ) : Bool :=
  Rational.codeEqual rel (wordCode B ps js) [1]

theorem wordTest_primrec :
    Primrec₂ (fun (z : List Rational.Code × ℕ × List Code) => wordTest z.1 z.2.1 z.2.2) := by
  have h : Primrec (fun z : (List Rational.Code × ℕ × List Code) × List ℕ => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hc := wordCode_primrec.comp h Primrec.snd
  have ht := Rational.codeEqual_primrec.comp (Primrec.fst.comp Primrec.fst)
    (hc.pair (Primrec.const [1]))
  exact Primrec₂.mk (ht.of_eq fun _ => rfl)

variable {K : Type*} [Field K] {a : K}

theorem wordCode_aux {n : ℕ} (x : Fin n → Kˣ) (j : Fin n → ℕ) (B : ℕ)
    {ps : List Code} (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K)))
    {p : Code} {y : K} (hy : Represents a p y) :
    Represents a (ps.foldl (appendPower B) (List.ofFn j, p)).2
      (y * ((groupWord x (fun i => (j i : ℤ) - B) : Kˣ) : K)) := by
  induction n generalizing ps p y with
  | zero =>
    rw [List.ofFn_zero] at hx
    have he : ps = [] := List.forall₂_nil_right_iff.mp hx
    simpa [he, groupWord] using hy
  | succ n ih =>
    rw [List.ofFn_succ] at hx
    obtain ⟨c, cs, hc, hcs, rfl⟩ := List.forall₂_cons_right_iff.mp hx
    rw [List.ofFn_succ, List.foldl_cons]
    have hz := ih (fun i => x i.succ) (fun i => j i.succ) hcs
      (hy.mul ((hc.pow (j 0)).div (hc.pow B)))
    rw [groupWord, Fin.prod_univ_succ, zpow_sub, zpow_natCast, zpow_natCast,
      Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← div_eq_mul_inv, ← mul_assoc]
    exact hz

theorem wordTest_iff [CharZero K] {rel : List Rational.Code} (hr : Rational.Relation a rel)
    {n : ℕ} (x : Fin n → Kˣ) (j : Fin n → ℕ) (B : ℕ)
    {ps : List Code} (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K))) :
    wordTest rel B ps (List.ofFn j) = true ↔ groupWord x (fun i => (j i : ℤ) - B) = 1 := by
  rw [wordTest, wordCode, Rational.codeEqual_iff hr (wordCode_aux x j B hx (one a)) (one a), one_mul]
  exact ⟨fun h => Units.ext h, fun h => by rw [h, Units.val_one]⟩

end Q474.Decision.FieldCode
