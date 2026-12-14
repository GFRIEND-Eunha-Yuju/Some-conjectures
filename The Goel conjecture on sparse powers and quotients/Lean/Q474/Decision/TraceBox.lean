import Q474.Decision.FieldSemantics

namespace Q474.Decision.FieldCode

/-- Coordinates are shifted by B, so that the enumeration uses natural numbers. -/
def box (B n : ℕ) : List (List ℕ) :=
  Nat.rec (motive := fun _ => List (List ℕ)) [[]]
    (fun _ ls => (List.range (2 * B + 1)).flatMap fun i => ls.map (fun l => i :: l)) n

theorem box_primrec : Primrec₂ box := by
  have hs : Primrec₂ (fun (z : (ℕ × ℕ × List (List ℕ)) × ℕ) (l : List ℕ) => z.2 :: l) :=
    Primrec₂.mk (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hm : Primrec₂ (fun (z : ℕ × ℕ × List (List ℕ)) (i : ℕ) =>
      z.2.2.map fun l => i :: l) :=
    Primrec₂.mk (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hs)
  have hr : Primrec (fun z : ℕ × ℕ × List (List ℕ) => List.range (2 * z.1 + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
  have hstep : Primrec₂ (fun (B : ℕ) (t : ℕ × List (List ℕ)) =>
      (List.range (2 * B + 1)).flatMap fun i => t.2.map (fun l => i :: l)) :=
    Primrec₂.mk (Primrec.list_flatMap hr hm)
  exact Primrec.nat_rec (Primrec.const [[]]) hstep

theorem mem_box {B n : ℕ} (l : List ℕ) :
    l ∈ box B n ↔ l.length = n ∧ ∀ i ∈ l, i ≤ 2 * B := by
  induction n generalizing l with
  | zero => cases l <;> simp [box]
  | succ n ih =>
    change l ∈ ((List.range (2 * B + 1)).flatMap fun i =>
      (box B n).map (fun t => i :: t)) ↔ _
    constructor
    · intro h
      obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hlen, hall⟩ := (ih t).mp ht
      refine ⟨by simp [hlen], ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Nat.le_of_lt_succ (List.mem_range.mp hi)
      · exact hall j hj
    · rintro ⟨hlen, hall⟩
      cases l with
      | nil => simp at hlen
      | cons i t =>
        refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr
          (Nat.lt_succ_of_le (hall i (by simp))), ?_⟩
        exact List.mem_map.mpr ⟨t, (ih t).mpr ⟨by simpa using hlen,
          fun j hj => hall j (List.mem_cons_of_mem i hj)⟩, rfl⟩

private theorem zipCodes_primrec :
    Primrec₂ (fun (basis : List Code) (js : List ℕ) => basis.zip js) := by
  have hr : Primrec (fun z : List Code × List ℕ =>
      List.range (min z.1.length z.2.length)) :=
    Primrec.list_range.comp (Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd))
  have hp : Primrec₂ (fun (z : List Code × List ℕ) (i : ℕ) =>
      (z.1.getD i [], z.2.getD i 0)) :=
    Primrec₂.mk (((Primrec.list_getD ([] : Code)).comp
      (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  refine Primrec₂.mk ((Primrec.list_map hr hp).of_eq ?_)
  intro z
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < z.1.length ∧ i < z.2.length := by simpa [lt_min_iff] using hi
    simp [List.getD_eq_getElem?_getD, h.1, h.2]

/-- Arithmetic subtraction takes place in the field, after both natural
numbers have been encoded. -/
def linearCode (B : ℕ) (basis : List Code) (js : List ℕ) : Code :=
  (basis.zip js).foldr (fun t acc =>
    binary 2 (binary 4 (binary 3 (natCode t.2) (natCode B)) t.1) acc) [6]

theorem linearCode_primrec :
    Primrec₂ (fun (u : ℕ × List Code) (js : List ℕ) => linearCode u.1 u.2 js) := by
  have hs : Primrec₂ (fun (z : (ℕ × List Code) × List ℕ) (t : (Code × ℕ) × Code) =>
      binary 2 (binary 4 (binary 3 (natCode t.1.2) (natCode z.1.1)) t.1.1) t.2) :=
    Primrec₂.mk ((binary_primrec 2).comp
      ((binary_primrec 4).comp
        ((binary_primrec 3).comp
          (natCode_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (natCode_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk (Primrec.list_foldr
    (zipCodes_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const [6]) hs)

theorem linearCode_represents {K : Type*} [Field K] {a : K} {basis : List Code}
    {values : List K} (h : List.Forall₂ (Represents a) basis values) (B : ℕ) (js : List ℕ) :
    Represents a (linearCode B basis js)
      ((values.zip js).map (fun t => ((t.2 : K) - (B : K)) * t.1)).sum := by
  induction h generalizing js with
  | nil => exact zero a
  | cons hx _ ih =>
    cases js with
    | nil => exact zero a
    | cons j js =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      exact (((natCode_represents a j).sub (natCode_represents a B)).mul hx).add (ih js)

end Q474.Decision.FieldCode
