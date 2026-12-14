import Q474.Decision.FieldCode

namespace Q474.Decision.FieldCode

def natCode (n : ℕ) : Code :=
  Nat.rec (motive := fun _ => Code) [6] (fun _ p => binary 2 p [1]) n

def horner (l : List Code) (n : ℕ) : Code :=
  l.foldr (fun c acc => binary 2 c (binary 4 (natCode n) acc)) [6]

def evalSum (l : List (List Code × Code)) (n : ℕ) : Code :=
  l.foldr (fun t acc => binary 2 (binary 4 (horner t.1 n) (power t.2 n)) acc) [6]

theorem natCode_primrec : Primrec natCode := by
  have hs : Primrec₂ (fun (_ : ℕ) (p : Code) => binary 2 p [1]) :=
    Primrec₂.mk ((binary_primrec 2).comp Primrec.snd (Primrec.const [1]))
  exact Primrec.nat_rec₁ [6] hs

theorem horner_primrec : Primrec₂ horner := by
  have hs : Primrec₂ (fun (z : List Code × ℕ) (t : Code × Code) =>
      binary 2 t.1 (binary 4 (natCode z.2) t.2)) :=
    Primrec₂.mk ((binary_primrec 2).comp (Primrec.fst.comp Primrec.snd)
      ((binary_primrec 4).comp (natCode_primrec.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))
  exact Primrec₂.mk (Primrec.list_foldr Primrec.fst (Primrec.const [6]) hs)

theorem evalSum_primrec : Primrec₂ evalSum := by
  have hs : Primrec₂ (fun (z : List (List Code × Code) × ℕ) (t : (List Code × Code) × Code) =>
      binary 2 (binary 4 (horner t.1.1 z.2) (power t.1.2 z.2)) t.2) :=
    Primrec₂.mk ((binary_primrec 2).comp
      ((binary_primrec 4).comp
        (horner_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst))
        (power_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk (Primrec.list_foldr Primrec.fst (Primrec.const [6]) hs)

end Q474.Decision.FieldCode
