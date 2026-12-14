import Q474.Decision.CoordinatePair

namespace Q474.Decision.FieldCode

def trimBases (rel : List Rational.Code) (L : List (List Code × Code)) :=
  L.foldr (fun x l => bif Rational.codeZero rel x.2 then l else x :: l) []

theorem trimBases_primrec : Primrec₂ trimBases := by
  have h : Primrec₂ (fun (u : SeriesInput)
      (t : (List Code × Code) × List (List Code × Code)) =>
      bif Rational.codeZero u.1 t.1.2 then t.2 else t.1 :: t.2) :=
    Primrec₂.mk (Primrec.cond
      (Rational.codeZero_primrec.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  exact Primrec₂.mk (Primrec.list_foldr Primrec.snd (Primrec.const []) h)

def trimPair (u : QuotientInput) : QuotientInput :=
  (u.1,u.2.1,trimBases u.1 u.2.2.1,trimBases u.1 u.2.2.2)

theorem trimPair_primrec : Primrec trimPair := by
  have ht : Primrec (fun u : QuotientInput => u.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    ((trimBases_primrec.comp Primrec.fst (Primrec.fst.comp ht)).pair
      (trimBases_primrec.comp Primrec.fst (Primrec.snd.comp ht))))

theorem trimmedCoordinates_partrec :
    Partrec (fun u : QuotientInput => pairCoordinates (trimPair u)) :=
  pairCoordinates_partrec.comp trimPair_primrec.to_comp

variable {K : Type*} [Field K] [CharZero K] {a : K} {rel : List Rational.Code}

theorem trimBases_correct (hr : Rational.Relation a rel)
    {L : List (List Code × Code)} {F : List (List K × K)}
    (h : SeriesRepresents a L F) :
    ∃ F', SeriesRepresents a (trimBases rel L) F' ∧ (∀ t ∈ F', t.2 ≠ 0) ∧
      ∀ n : ℕ, 0 < n → seriesValue F n = seriesValue F' n := by
  unfold SeriesRepresents at h
  induction h with
  | nil => exact ⟨[], .nil, by simp, fun _ _ => rfl⟩
  | @cons x y xs ys hxy _ ih =>
    obtain ⟨F',h',hne,he⟩ := ih
    change ∃ F', SeriesRepresents a (bif Rational.codeZero rel x.2 then trimBases rel xs
        else x :: trimBases rel xs) F' ∧ _
    by_cases hz : y.2 = 0
    · rw [(Rational.codeZero_iff hr hxy.2).mpr hz]
      refine ⟨F', h', hne, fun n hn => ?_⟩
      rw [← he n hn]
      simp [seriesValue, hz, zero_pow hn.ne']
    · rw [Bool.eq_false_iff.mpr (mt (Rational.codeZero_iff hr hxy.2).mp hz)]
      refine ⟨y :: F', .cons hxy h', List.forall_mem_cons.mpr ⟨hz, hne⟩,
        fun n hn => ?_⟩
      simp only [seriesValue, List.map_cons, List.sum_cons]
      exact congrArg (_ + ·) (he n hn)

end Q474.Decision.FieldCode
