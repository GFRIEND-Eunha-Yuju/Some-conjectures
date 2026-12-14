import Q474.Decision.BoxSearch
import Q474.Decision.TraceBudget
import Q474.Decision.TraceDigits
import Q474.Decision.TraceCoordinates

/-! A uniform bounded test for positive powers in a presented number field. -/
namespace Q474.Decision.FieldCode

def detect (rel : List Rational.Code) (basis : List Code) (d : ℕ) (p : Code) : Bool :=
  let q := Rational.powerTarget rel p d
  boxSearch rel q basis d (Rational.commonDen q) (Rational.traceBudget rel q)

theorem boxSearch_comp {α : Type*} [Primcodable α] {r q : α → List Rational.Code}
    {v : α → List Code} {d D B : α → ℕ} (hr : Primrec r) (hq : Primrec q) (hv : Primrec v)
    (hd : Primrec d) (hD : Primrec D) (hB : Primrec B) :
    Primrec (fun x => boxSearch (r x) (q x) (v x) (d x) (D x) (B x)) := by
  have ht := hr.pair (hq.pair (hv.pair (hd.pair (hD.pair hB))))
  exact (boxSearch_primrec.comp ht).of_eq fun _ => rfl

theorem detect_comp {α : Type*} [Primcodable α] {r : α → List Rational.Code}
    {v : α → List Code} {d : α → ℕ} {p : α → Code}
    (hr : Primrec r) (hv : Primrec v) (hd : Primrec d) (hp : Primrec p) :
    Primrec (fun x => detect (r x) (v x) (d x) (p x)) := by
  have hq := Rational.powerTarget_primrec.comp hr (hp.pair hd)
  have hD := Rational.commonDen_primrec.comp hq
  have hB := Rational.traceBudget_primrec.comp hr hq
  exact (boxSearch_comp hr hq hv hd hD hB).of_eq fun _ => rfl

theorem detect_primrec :
    Primrec₂ (fun (z : List Rational.Code × List Code × ℕ) p =>
      detect z.1 z.2.1 z.2.2 p) := by
  have hr : Primrec (fun z : (List Rational.Code × List Code × ℕ) × Code => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun z : (List Rational.Code × List Code × ℕ) × Code => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have h := detect_comp hr (Primrec.fst.comp ht) (Primrec.snd.comp ht) Primrec.snd
  exact Primrec₂.mk h

variable {K : Type*} [Field K] [NumberField K] {a : K}

theorem boxSearch_complete (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) {rel : List Rational.Code} {basis : List Code}
    (hr : Rational.Relation a rel)
    (hb : List.Forall₂ (Represents a) basis (List.ofFn (traceDualPower a hgen)))
    {d : ℕ} (hd : 0 < d) (q : List Rational.Code) :
    boxSearch rel q basis d (Rational.commonDen q) (Rational.traceBudget rel q) = true ↔
      ∃ x : K, x ^ d = Rational.eval a q := by
  rw [boxSearch_iff hr hb]
  constructor
  · rintro ⟨js, _, h⟩
    exact ⟨_, h⟩
  · rintro ⟨x, hx⟩
    obtain ⟨t, ht, he⟩ := trace_root_box a hgen (Rational.rootBound rel)
      (Rational.valueBound rel q) (Rational.commonDen q) (Nat.succ_pos _) (Nat.succ_pos _)
      (Rational.commonDen_pos q) ha _ (Rational.eval_integral ha q)
      (Rational.root_norm hr) (Rational.valueBound_spec hr q) hd hx
    have hm : ∀ i, (t i).natAbs ≤ Rational.traceBudget rel q := by
      simpa only [Rational.traceBudget, hr.1] using ht
    obtain ⟨js, hjs, hs⟩ := trace_digits (traceDualPower a hgen) t hm
    have hl : basis.length = (minpoly ℚ a).natDegree := by simpa using hb.length_eq
    exact ⟨js, by rwa [hl], by rw [hs, ← he]; exact hx⟩

theorem detect_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) {rel : List Rational.Code} {basis : List Code}
    (hr : Rational.Relation a rel)
    (hb : List.Forall₂ (Represents a) basis (List.ofFn (traceDualPower a hgen)))
    {d : ℕ} (hd : 0 < d) (p : Code) (y : K) (hy : Represents a p y) :
    detect rel basis d p = true ↔ ∃ x : K, x ^ d = y :=
  (boxSearch_complete hgen ha hr hb hd _).trans (Rational.powerTarget_iff hr hy hd)

end Q474.Decision.FieldCode
