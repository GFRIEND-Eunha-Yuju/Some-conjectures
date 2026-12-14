import Q474.Decision.FieldCode

namespace Q474.Decision.FieldCode

variable {A : Type*}

private def applyBinary (op : A → A → A) (s : List A) : List A :=
  List.casesOn s [] fun y ys =>
    List.casesOn ys [] fun x xs => op x y :: xs

def stackStep (gen z o : A) (add sub mul div : A → A → A) (pw : A → ℕ → A)
    (s : List A) (i : ℕ) : List A :=
  if i = 0 then gen :: s
  else if i = 1 then o :: s
  else if i = 2 then applyBinary add s
  else if i = 3 then applyBinary sub s
  else if i = 4 then applyBinary mul s
  else if i = 5 then applyBinary div s
  else if i = 6 then z :: s
  else List.casesOn s [] fun x xs => pw x (i - 7) :: xs

def stackRun (gen z o : A) (add sub mul div : A → A → A) (pw : A → ℕ → A)
    (p : Code) : List A :=
  p.foldl (stackStep gen z o add sub mul div pw) []

section Primitive

variable {α : Type*} [Primcodable α] [Primcodable A]

private theorem applyBinary_primrec {op : α → A → A → A}
    (hop : Primrec₂ (fun (x : α) (t : A × A) => op x t.1 t.2)) :
    Primrec₂ (fun x s => applyBinary (op x) s) := by
  have htop : Primrec₂ (fun (u : (α × List A) × A × List A) (v : A × List A) =>
      op u.1.1 v.1 u.2.1 :: v.2) :=
    Primrec₂.mk (Primrec.list_cons.comp
      (hop.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        ((Primrec.fst.comp Primrec.snd).pair
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd))
  have hnext : Primrec₂ (fun (u : α × List A) (v : A × List A) =>
      List.casesOn (motive := fun _ => List A) v.2 [] fun x xs => op u.1 x v.1 :: xs) :=
    Primrec₂.mk (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const []) htop)
  exact Primrec₂.mk (Primrec.list_casesOn Primrec.snd (Primrec.const []) hnext)

variable {gen z o : α → A} {add sub mul div : α → A → A → A} {pw : α → A → ℕ → A}
  (hg : Primrec gen) (hz : Primrec z) (ho : Primrec o)
  (ha : Primrec₂ (fun (x : α) (t : A × A) => add x t.1 t.2))
  (hs : Primrec₂ (fun (x : α) (t : A × A) => sub x t.1 t.2))
  (hm : Primrec₂ (fun (x : α) (t : A × A) => mul x t.1 t.2))
  (hd : Primrec₂ (fun (x : α) (t : A × A) => div x t.1 t.2))
  (hp : Primrec₂ (fun (x : α) (t : A × ℕ) => pw x t.1 t.2))

include hg hz ho ha hs hm hd hp

theorem stackStep_primrec :
    Primrec₂ (fun x (u : List A × ℕ) =>
      stackStep (gen x) (z x) (o x) (add x) (sub x) (mul x) (div x) (pw x) u.1 u.2) := by
  have hstack : Primrec (fun u : α × List A × ℕ => u.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun u : α × List A × ℕ => u.2.2) := Primrec.snd.comp Primrec.snd
  have hmatch (n : ℕ) : PrimrecPred (fun u : α × List A × ℕ => u.2.2 = n) :=
    Primrec.eq.comp hi (Primrec.const n)
  have hexp : Primrec (fun u : α × List A × ℕ => u.2.2 - 7) :=
    Primrec.nat_sub.comp hi (Primrec.const 7)
  have hpush : Primrec₂ (fun (u : α × List A × ℕ) (v : A × List A) =>
      pw u.1 v.1 (u.2.2 - 7) :: v.2) :=
    Primrec₂.mk (Primrec.list_cons.comp
      (hp.comp (Primrec.fst.comp Primrec.fst)
        ((Primrec.fst.comp Primrec.snd).pair (hexp.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk <|
    Primrec.ite (hmatch 0) (Primrec.list_cons.comp (hg.comp Primrec.fst) hstack) <|
    Primrec.ite (hmatch 1) (Primrec.list_cons.comp (ho.comp Primrec.fst) hstack) <|
    Primrec.ite (hmatch 2) ((applyBinary_primrec (op := add) ha).comp Primrec.fst hstack) <|
    Primrec.ite (hmatch 3) ((applyBinary_primrec (op := sub) hs).comp Primrec.fst hstack) <|
    Primrec.ite (hmatch 4) ((applyBinary_primrec (op := mul) hm).comp Primrec.fst hstack) <|
    Primrec.ite (hmatch 5) ((applyBinary_primrec (op := div) hd).comp Primrec.fst hstack) <|
    Primrec.ite (hmatch 6) (Primrec.list_cons.comp (hz.comp Primrec.fst) hstack) <|
    Primrec.list_casesOn hstack (Primrec.const []) hpush

theorem stackRun_primrec :
    Primrec₂ (fun x p =>
      stackRun (gen x) (z x) (o x) (add x) (sub x) (mul x) (div x) (pw x) p) := by
  have hstep := stackStep_primrec (add := add) (sub := sub) (mul := mul) (div := div)
    (pw := pw) hg hz ho ha hs hm hd hp
  have hf : Primrec₂ (fun (u : α × Code) (v : List A × ℕ) =>
      stackStep (gen u.1) (z u.1) (o u.1) (add u.1) (sub u.1) (mul u.1) (div u.1)
        (pw u.1) v.1 v.2) :=
    Primrec₂.mk (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec₂.mk (Primrec.list_foldl Primrec.snd (Primrec.const []) hf)

end Primitive

section Semantics

variable {K : Type*} [Field K] {a : K} {gen z o : A} {add sub mul div : A → A → A}
  {pw : A → ℕ → A} (R : A → K → Prop)
  (hg : R gen a) (hz : R z 0) (ho : R o 1)
  (ha : ∀ {x y : A} {u v : K}, R x u → R y v → R (add x y) (u + v))
  (hs : ∀ {x y : A} {u v : K}, R x u → R y v → R (sub x y) (u - v))
  (hm : ∀ {x y : A} {u v : K}, R x u → R y v → R (mul x y) (u * v))
  (hd : ∀ {x y : A} {u v : K}, R x u → R y v → R (div x y) (u / v))
  (hp : ∀ {x : A} {u : K}, R x u → ∀ n : ℕ, R (pw x n) (u ^ n))

include hg hz ho ha hs hm hd hp

theorem stackStep_rel {s : List A} {t : List K} (h : List.Forall₂ R s t) (i : ℕ) :
    List.Forall₂ R (stackStep gen z o add sub mul div pw s i) (instr a t i) := by
  match i with
  | 0 => exact .cons hg h
  | 1 => exact .cons ho h
  | 2 =>
    cases h with
    | nil => exact .nil
    | cons hy h =>
      cases h with
      | nil => exact .nil
      | cons hx h => exact .cons (ha hx hy) h
  | 3 =>
    cases h with
    | nil => exact .nil
    | cons hy h =>
      cases h with
      | nil => exact .nil
      | cons hx h => exact .cons (hs hx hy) h
  | 4 =>
    cases h with
    | nil => exact .nil
    | cons hy h =>
      cases h with
      | nil => exact .nil
      | cons hx h => exact .cons (hm hx hy) h
  | 5 =>
    cases h with
    | nil => exact .nil
    | cons hy h =>
      cases h with
      | nil => exact .nil
      | cons hx h => exact .cons (hd hx hy) h
  | 6 => exact .cons hz h
  | n + 7 =>
    have h0 : n + 7 ≠ 0 := by omega
    have h1 : n + 7 ≠ 1 := by omega
    have h2 : n + 7 ≠ 2 := by omega
    have h3 : n + 7 ≠ 3 := by omega
    have h4 : n + 7 ≠ 4 := by omega
    have h5 : n + 7 ≠ 5 := by omega
    have h6 : n + 7 ≠ 6 := by omega
    simp only [stackStep, h0, h1, h2, h3, h4, h5, h6, ite_false, Nat.add_sub_cancel]
    cases h with
    | nil => exact .nil
    | cons hx h => exact .cons (hp hx n) h

theorem stackRun_rel (p : Code) :
    List.Forall₂ R (stackRun gen z o add sub mul div pw p) (p.foldl (instr a) []) := by
  have hfold (q : Code) (s : List A) (t : List K) (h : List.Forall₂ R s t) :
      List.Forall₂ R (q.foldl (stackStep gen z o add sub mul div pw) s)
        (q.foldl (instr a) t) := by
    induction q generalizing s t with
    | nil => exact h
    | cons i q ih => exact ih _ _ (stackStep_rel R hg hz ho ha hs hm hd hp h i)
  exact hfold p [] [] .nil

theorem stackRun_represents {p : Code} {v : K} (h : Represents a p v) :
    R ((stackRun gen z o add sub mul div pw p).getD 0 z) v := by
  have hr := stackRun_rel R hg hz ho ha hs hm hd hp p
  rw [h []] at hr
  generalize stackRun gen z o add sub mul div pw p = l at hr ⊢
  cases hr with
  | cons hx _ => exact hx

end Semantics

end Q474.Decision.FieldCode
