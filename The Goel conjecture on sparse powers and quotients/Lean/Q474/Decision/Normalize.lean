import Q474.Decision.FindCode
import Q474.Decision.BoxSearch
import Q474.Decision.Bounds
import Q474.Decision.Coordinates

namespace Q474.Decision.Rational

def rowOK (rel : List Code) (p : FieldCode.Code) (q : List Code) : Bool :=
  checkPower rel q 1 p

theorem rowOK_primrec :
    Primrec₂ (fun (z : List Code × FieldCode.Code) => rowOK z.1 z.2) :=
  Primrec₂.mk (checkPower_primrec.comp
    ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair (Primrec.const 1)))
    (Primrec.snd.comp Primrec.fst))

def coverOK (rel : List Code) (ps : List FieldCode.Code) (qs : List (List Code)) : Bool :=
  ps.all fun p => qs.any (rowOK rel p)

set_option maxHeartbeats 800000 in
theorem coverOK_primrec :
    Primrec₂ (fun (z : List Code × List FieldCode.Code) => coverOK z.1 z.2) := by
  have h : Primrec₂ (fun (z : (List Code × List FieldCode.Code) × List (List Code))
      (p : FieldCode.Code) => z.2.any (rowOK z.1.1 p)) :=
    Primrec₂.mk ((FieldCode.any_primrec rowOK_primrec).comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
      (Primrec.snd.comp Primrec.fst))
  exact Primrec₂.mk ((list_all_primrec₂ h).comp Primrec.id (Primrec.snd.comp Primrec.fst))

def bundleDen (qs : List (List Code)) : ℕ := (qs.map commonDen).prod

theorem bundleDen_primrec : Primrec bundleDen := by
  have hs : Primrec₂ (fun (_ : List (List Code)) (t : List Code × ℕ) =>
      commonDen t.1 * t.2) :=
    Primrec₂.mk (Primrec.nat_mul.comp (commonDen_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_foldr Primrec.id (Primrec.const 1) hs).of_eq ?_
  intro qs
  induction qs <;> simp [bundleDen, *] at *

theorem bundleDen_pos (qs : List (List Code)) : 0 < bundleDen qs := by
  induction qs with
  | nil => exact Nat.zero_lt_one
  | cons q qs ih =>
    rw [bundleDen, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (commonDen_pos q) ih

theorem commonDen_dvd {q : List Code} {qs : List (List Code)} (h : q ∈ qs) :
    commonDen q ∣ bundleDen qs := by
  induction qs with
  | nil => simp at h
  | cons r qs ih =>
    rw [bundleDen, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

variable {K : Type*} [Field K] [NumberField K] {a x : K} {rel : List Code}

theorem rowOK_iff (hr : Relation a rel) {p : FieldCode.Code}
    (hp : FieldCode.Represents a p x) (q : List Code) :
    rowOK rel p q = true ↔ x = eval a q := by
  simpa only [rowOK, pow_one] using checkPower_iff hr q 1 hp

theorem rowOK_exists (hr : Relation a rel)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) {p : FieldCode.Code}
    (hp : FieldCode.Represents a p x) : ∃ q, rowOK rel p q = true := by
  obtain ⟨l, hl, he⟩ := FieldCode.exists_horner_coordinates a (IsIntegral.of_finite ℚ a) hgen x
  obtain ⟨q, rfl⟩ : ∃ q : List Code, q.map decode = l := by
    clear he hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons c l ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨d, hd⟩ := decode_surjective c
      exact ⟨d :: q, by rw [List.map_cons, hd, hq]⟩
  exact ⟨q, (rowOK_iff hr hp q).mpr (by
    simpa only [eval, List.map_map, Function.comp_def] using he)⟩

theorem coverOK_exists (hr : Relation a rel)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    {ps : List FieldCode.Code} {vs : List K}
    (hp : List.Forall₂ (FieldCode.Represents a) ps vs) : ∃ qs, coverOK rel ps qs = true := by
  simp only [coverOK, List.all_eq_true, List.any_eq_true]
  induction hp with
  | nil => exact ⟨[], by simp⟩
  | cons h _ ih =>
    obtain ⟨q, hq⟩ := rowOK_exists hr hgen h
    obtain ⟨qs, hqs⟩ := ih
    refine ⟨q :: qs, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨q, by simp, hq⟩
    · obtain ⟨r, hr', he⟩ := hqs p hp
      exact ⟨r, List.mem_cons_of_mem q hr', he⟩

theorem coverOK_integral (hr : Relation a rel) (ha : IsIntegral ℤ a)
    {ps : List FieldCode.Code} {vs : List K} {qs : List (List Code)}
    (hp : List.Forall₂ (FieldCode.Represents a) ps vs) (hq : coverOK rel ps qs = true) :
    ∀ v ∈ vs, IsIntegral ℤ ((bundleDen qs : K) * v) := by
  simp only [coverOK, List.all_eq_true, List.any_eq_true] at hq
  induction hp with
  | nil => simp
  | @cons p v ps vs h _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨q, hm, he⟩ := hq p (by simp)
      rw [(rowOK_iff hr h _).mp he]
      obtain ⟨k, hk⟩ := commonDen_dvd hm
      rw [hk, Nat.cast_mul, mul_comm _ (k : K), mul_assoc]
      have hi : IsIntegral ℤ (k : K) := by
        simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (k : ℤ)))
      exact hi.mul (eval_integral ha q)
    · exact ih (fun r hr' => hq r (List.mem_cons_of_mem p hr')) x hx

end Q474.Decision.Rational
