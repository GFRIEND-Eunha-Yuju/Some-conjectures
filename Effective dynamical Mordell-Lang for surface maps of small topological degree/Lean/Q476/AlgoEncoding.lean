import Q476.AlgoEquations

/-! Computable coding of polynomial syntax and finite lists of charts.
The parser reads prefix notation from right to left and requires one root. -/

namespace Q476.Algo

variable {σ : Type*} {K : Type*}

namespace PolyEncoding

abbrev Token (σ : Type*) (K : Type*) := (K ⊕ σ) ⊕ (Bool ⊕ ℕ)

/-- The second argument is the suffix, so no list append is needed. -/
def write : PolyExpr σ K → List (Token σ K) → List (Token σ K)
  | .const a, ts => .inl (.inl a) :: ts
  | .var i, ts => .inl (.inr i) :: ts
  | .add p q, ts => .inr (.inl false) :: write p (write q ts)
  | .mul p q, ts => .inr (.inl true) :: write p (write q ts)
  | .pow p n, ts => .inr (.inr n) :: write p ts

def readToken : Token σ K → Option (List (PolyExpr σ K)) → Option (List (PolyExpr σ K))
  | .inl (.inl a), some stack => some (.const a :: stack)
  | .inl (.inr i), some stack => some (.var i :: stack)
  | .inr (.inl false), some (p :: q :: stack) => some (.add p q :: stack)
  | .inr (.inl true), some (p :: q :: stack) => some (.mul p q :: stack)
  | .inr (.inr n), some (p :: stack) => some (.pow p n :: stack)
  | _, _ => none

theorem read_write (p : PolyExpr σ K) (ts : List (Token σ K)) (stack : List (PolyExpr σ K))
    (h : ts.foldr readToken (some []) = some stack) :
    (write p ts).foldr readToken (some []) = some (p :: stack) := by
  induction p generalizing ts stack with
  | const a => simp only [write, List.foldr_cons, h, readToken]
  | var i => simp only [write, List.foldr_cons, h, readToken]
  | add p q hp hq =>
    have hpair := hp (write q ts) (q :: stack) (hq ts stack h)
    simp only [write, List.foldr_cons, hpair, readToken]
  | mul p q hp hq =>
    have hpair := hp (write q ts) (q :: stack) (hq ts stack h)
    simp only [write, List.foldr_cons, hpair, readToken]
  | pow p n hp =>
    simp only [write, List.foldr_cons, hp ts stack h, readToken]

def parse (ts : List (Token σ K)) : Option (PolyExpr σ K) :=
  match ts.foldr readToken (some []) with
  | some [p] => some p
  | _ => none

theorem parse_write (p : PolyExpr σ K) : parse (write p []) = some p := by
  simp only [parse, read_write p [] [] rfl]

def parseTuple (d : ℕ) (ps : List (PolyExpr σ K)) : Option (Fin d → PolyExpr σ K) :=
  if h : ps.length = d then
    some (fun i : Fin d => ps[i.val]'(by rw [h]; exact i.isLt))
  else none

theorem parseTuple_ofFn {d : ℕ} (f : Fin d → PolyExpr σ K) :
    parseTuple d (List.ofFn f) = some f := by
  simp [parseTuple]

end PolyEncoding

variable [Encodable σ] [Encodable K]

instance instEncodablePolyExpr : Encodable (PolyExpr σ K) :=
  Encodable.ofLeftInjection (fun p => PolyEncoding.write p [])
    PolyEncoding.parse PolyEncoding.parse_write

instance instEncodablePolyExprTuple {d : ℕ} : Encodable (Fin d → PolyExpr σ K) :=
  Encodable.ofLeftInjection List.ofFn (PolyEncoding.parseTuple d) PolyEncoding.parseTuple_ofFn

def decodeChartList (d : ℕ) (n : ℕ) : Option (List (Fin d → PolyExpr σ K)) :=
  Encodable.decode n

theorem decodeChartList_complete {d : ℕ} (charts : List (Fin d → PolyExpr σ K)) :
    ∃ n : ℕ, decodeChartList d n = some charts :=
  ⟨Encodable.encode charts, Encodable.encodek charts⟩

end Q476.Algo
