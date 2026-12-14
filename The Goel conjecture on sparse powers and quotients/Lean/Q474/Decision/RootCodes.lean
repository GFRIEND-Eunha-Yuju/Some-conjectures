import Q474.Decision.DualOutput

namespace Q474.Decision.FieldCode

def polynomialCode (p : List Rational.Code) : Code :=
  atGenerator (p.map rationalInstruction)

theorem polynomialCode_primrec : Primrec polynomialCode := by
  have h : Primrec₂ (fun (_ : List Rational.Code) (c : Rational.Code) => rationalInstruction c) :=
    Primrec₂.mk (rationalInstruction_primrec.comp Primrec.snd)
  exact atGenerator_primrec.comp (Primrec.list_map Primrec.id h)

theorem polynomialCode_correct {K : Type*} [Field K] [CharZero K] (a : K)
    (p : List Rational.Code) : Represents a (polynomialCode p) (Rational.eval a p) := by
  apply atGenerator_represents
  induction p with
  | nil => exact .nil
  | cons c p ih => exact .cons (rationalInstruction_represents a c) ih

abbrev RootInput := List Rational.Code × ℕ × Code

def rootPool (u : RootInput) : List Code :=
  let q := Rational.powerTarget u.1 u.2.2 u.2.1
  candidates (dualCodes u.1) (Rational.commonDen q) (Rational.traceBudget u.1 q)

def rootResult (u : RootInput) (p : Code) : Option Code :=
  let q := Rational.powerTarget u.1 u.2.2 u.2.1
  bif Rational.checkPower u.1 q u.2.1 p then
    some (binary 5 p (polynomialCode (Rational.value u.1 u.2.2).2)) else none

def rootCodes (u : RootInput) : List Code := (rootPool u).filterMap (rootResult u)

theorem rootPool_primrec : Primrec rootPool := by
  have hr : Primrec (fun u : RootInput => u.1) := Primrec.fst
  have ht : Primrec (fun u : RootInput => (u.2.2, u.2.1)) :=
    (Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)
  have hq := Rational.powerTarget_primrec.comp hr ht
  have h := candidates_primrec.comp (dualCodes_primrec.comp hr)
    ((Rational.commonDen_primrec.comp hq).pair (Rational.traceBudget_primrec.comp hr hq))
  exact h.of_eq fun _ => rfl

theorem rootResult_primrec : Primrec₂ rootResult := by
  have hr : Primrec (fun z : RootInput × Code => z.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun z : RootInput × Code => z.1.2) := Primrec.snd.comp Primrec.fst
  have hd := Primrec.fst.comp ht
  have hx := Primrec.snd.comp ht
  have hq := Rational.powerTarget_primrec.comp hr (hx.pair hd)
  have hp := Rational.checkPower_primrec.comp (hr.pair (hq.pair hd)) Primrec.snd
  have hv := polynomialCode_primrec.comp (Primrec.snd.comp (Rational.value_primrec.comp hr hx))
  have hy := Primrec.option_some.comp ((binary_primrec 5).comp Primrec.snd hv)
  exact Primrec₂.mk ((Primrec.cond hp hy (Primrec.const none)).of_eq fun _ => rfl)

theorem rootCodes_primrec : Primrec rootCodes :=
  Primrec.listFilterMap rootPool_primrec rootResult_primrec

variable {K : Type*} [Field K] [NumberField K] {a y : K} {u : RootInput}

theorem rootCodes_nonempty (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1) (hd : 0 < u.2.1)
    (hy : Represents a u.2.2 y) :
    (∃ p, p ∈ rootCodes u) ↔ ∃ x : K, x ^ u.2.1 = y := by
  rw [← rawDetect_correct hgen ha hr hd _ _ hy]
  change (∃ p, p ∈ (rootPool u).filterMap (rootResult u)) ↔
    (rootPool u).any (Rational.checkPower u.1 (Rational.powerTarget u.1 u.2.2 u.2.1) u.2.1)
      = true
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp hp
    refine ⟨c, hc, ?_⟩
    cases h : Rational.checkPower u.1 (Rational.powerTarget u.1 u.2.2 u.2.1) u.2.1 c
    · simp [rootResult, h] at he
    · rfl
  · rintro ⟨c, hc, he⟩
    exact ⟨binary 5 c (polynomialCode (Rational.value u.1 u.2.2).2),
      List.mem_filterMap.mpr ⟨c, hc, by simp [rootResult, he]⟩⟩

theorem rootCodes_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a u.1) (hd : 0 < u.2.1)
    (hy : Represents a u.2.2 y) {p : Code} (hp : p ∈ rootCodes u) :
    ∃ x : K, Represents a p x ∧ x ^ u.2.1 = y := by
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp hp
  obtain ⟨js, _, rfl⟩ := List.mem_map.mp hc
  let q := Rational.powerTarget u.1 u.2.2 u.2.1
  let D := Rational.commonDen q
  let B := Rational.traceBudget u.1 q
  have hrep := (linearCode_represents (dualCodes_correct hr hgen) B js).div
    (natCode_represents a D)
  let t := binary 5 (linearCode B (dualCodes u.1) js) (natCode D)
  have ht : Rational.checkPower u.1 q u.2.1 t = true := by
    change (bif Rational.checkPower u.1 q u.2.1 t then
      some (binary 5 t (polynomialCode (Rational.value u.1 u.2.2).2)) else none) = some p at he
    cases h : Rational.checkPower u.1 q u.2.1 t with
    | false => simp [h] at he
    | true => rfl
  have hx := (Rational.checkPower_iff hr q u.2.1 hrep).mp ht
  have hv := Rational.denotes_value hr hy
  change (bif Rational.checkPower u.1 q u.2.1 t then
    some (binary 5 t (polynomialCode (Rational.value u.1 u.2.2).2)) else none) = some p at he
  rw [ht, Bool.cond_true, Option.some.injEq] at he
  rw [← he]
  refine ⟨_, hrep.div (polynomialCode_correct a _), ?_⟩
  rw [div_pow, hx]
  unfold q Rational.powerTarget
  rw [Rational.eval_reduce a u.1 hr.2, Rational.target, Rational.eval_lmul,
    Rational.eval_listPower, hv.2, mul_assoc, ← pow_succ', Nat.sub_add_cancel hd,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hv.1)]

end Q474.Decision.FieldCode
