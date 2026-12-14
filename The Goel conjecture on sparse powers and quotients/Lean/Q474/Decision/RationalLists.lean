import Q474.Decision.Rational
import Q474.Decision.ResidueState
import Mathlib.Data.Rat.Cast.CharZero

/-! Lists are coefficient vectors in increasing order of degree. Zero
coefficients at the high end are allowed throughout. -/
namespace Q474.Decision.Rational

def ladd : List Code → List Code → List Code
  | [], b => b
  | c :: a, b => add c (b.getD 0 zero) :: ladd a b.tail

def lscale (c : Code) (a : List Code) : List Code := a.map (mul c)

def lsub (a b : List Code) : List Code := ladd a (lscale (neg one) b)

def lmul (a b : List Code) : List Code :=
  a.foldr (fun c t => ladd (lscale c b) (zero :: t)) []

theorem length_ladd (a b : List Code) : (ladd a b).length ≤ max a.length b.length := by
  induction a generalizing b with
  | nil => exact le_max_right _ _
  | cons c a ih =>
    cases b with
    | nil =>
      have h := ih []
      simp only [ladd, List.length_cons, List.tail_nil, List.length_nil] at h ⊢
      omega
    | cons d b =>
      have h := ih b
      simp only [ladd, List.length_cons, List.tail_cons]
      omega

theorem length_lscale (c : Code) (a : List Code) : (lscale c a).length ≤ a.length := by
  simp [lscale]

theorem length_lsub (a b : List Code) : (lsub a b).length ≤ max a.length b.length := by
  simpa only [lsub, lscale, List.length_map] using length_ladd a (lscale (neg one) b)

private def step (s : List Code × List Code) (c : Code) : List Code × List Code :=
  (s.1.tail, add c (s.1.getD 0 zero) :: s.2)

private theorem fold_ladd (a b rev : List Code) :
    (a.foldl step (b, rev)).2.reverse ++ (a.foldl step (b, rev)).1 =
      rev.reverse ++ ladd a b := by
  induction a generalizing b rev with
  | nil => rfl
  | cons c a ih =>
    simp only [List.foldl_cons, step, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append, ladd]

theorem ladd_primrec : Primrec₂ ladd := by
  have hs : Primrec₂ (fun (_ : List Code × List Code) (t : (List Code × List Code) × Code) =>
      step t.1 t.2) := by
    have h : Primrec (fun z : (List Code × List Code) × ((List Code × List Code) × Code) =>
        z.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    exact Primrec₂.mk ((Primrec.list_tail.comp h).pair (Primrec.list_cons.comp
      (add_primrec.comp (Primrec.snd.comp Primrec.snd)
        ((Primrec.list_getD zero).comp h (Primrec.const 0)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
  have hf : Primrec (fun z : List Code × List Code => z.1.foldl step (z.2, [])) :=
    Primrec.list_foldl Primrec.fst (Primrec.snd.pair (Primrec.const [])) hs
  refine Primrec₂.mk ((Primrec.list_append.comp
    (Primrec.list_reverse.comp (Primrec.snd.comp hf)) (Primrec.fst.comp hf)).of_eq ?_)
  intro z
  simpa only [List.reverse_nil, List.nil_append] using fold_ladd z.1 z.2 []

theorem lscale_primrec : Primrec₂ lscale := by
  have hs : Primrec₂ (fun (z : Code × List Code) (c : Code) => mul z.1 c) :=
    Primrec₂.mk (mul_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec₂.mk (Primrec.list_map Primrec.snd hs)

theorem lsub_primrec : Primrec₂ lsub :=
  Primrec₂.mk (ladd_primrec.comp Primrec.fst
    (lscale_primrec.comp (Primrec.const (neg one)) Primrec.snd))

theorem lmul_primrec : Primrec₂ lmul := by
  have hs : Primrec₂ (fun (z : List Code × List Code) (t : Code × List Code) =>
      ladd (lscale t.1 z.2) (zero :: t.2)) :=
    Primrec₂.mk (ladd_primrec.comp
      (lscale_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.const zero) (Primrec.snd.comp Primrec.snd)))
  exact Primrec₂.mk (Primrec.list_foldr Primrec.fst (Primrec.const []) hs)

variable {K : Type*} [Field K]

def eval (x : K) (a : List Code) : K :=
  Q474.Decision.horner x (a.map (fun c => (decode c : K)))

@[simp] theorem eval_nil (x : K) : eval x [] = 0 := rfl

@[simp] theorem eval_cons (x : K) (c : Code) (a : List Code) :
    eval x (c :: a) = (decode c : K) + x * eval x a := rfl

variable [CharZero K]

@[simp] theorem eval_ladd (x : K) (a b : List Code) :
    eval x (ladd a b) = eval x a + eval x b := by
  induction a generalizing b with
  | nil => simp [ladd]
  | cons c a ih =>
    cases b with
    | nil => simp [ladd, List.getD, ih]
    | cons d b =>
      change eval x (add c d :: ladd a b) = eval x (c :: a) + eval x (d :: b)
      rw [eval_cons, decode_add, Rat.cast_add, ih, eval_cons, eval_cons]
      ring

@[simp] theorem eval_lscale (x : K) (c : Code) (a : List Code) :
    eval x (lscale c a) = (decode c : K) * eval x a := by
  induction a with
  | nil => simp [lscale]
  | cons d a ih =>
    change eval x (mul c d :: lscale c a) = (decode c : K) * eval x (d :: a)
    rw [eval_cons, decode_mul, Rat.cast_mul, ih, eval_cons]
    ring

@[simp] theorem eval_lsub (x : K) (a b : List Code) :
    eval x (lsub a b) = eval x a - eval x b := by
  simp [lsub, sub_eq_add_neg]

@[simp] theorem eval_lmul (x : K) (a b : List Code) :
    eval x (lmul a b) = eval x a * eval x b := by
  induction a with
  | nil => simp [lmul]
  | cons c a ih =>
    change eval x (ladd (lscale c b) (zero :: lmul a b)) = eval x (c :: a) * eval x b
    rw [eval_ladd, eval_lscale, eval_cons, decode_zero, Rat.cast_zero, ih, eval_cons]
    ring

end Q474.Decision.Rational
