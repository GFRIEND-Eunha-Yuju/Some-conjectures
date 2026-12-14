import Q474.Arithmetic.PairCutSpec
import Q474.Arithmetic.TwoCuts

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode Q474.Geometry
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField
noncomputable section

set_option maxHeartbeats 6000000 in
theorem effective_pair_cuts (hcut : EffectiveTorusPrime) (hnz : EffectiveTorusNonzero)
    (extra : Prop) (he : extra → EffectiveTorusExpansion) :
    Can (INPUT input : QuotientInput, ALL q : MarkedPair input,
      FIND bs : List ℕ, List.Forall₂ (PairCutSpec q extra) (List.range (autoStep input.1 1)) bs) := by
  have hsolve := effective_two_cuts hcut hnz extra he
  eff_intro input q
  let : ERep q.p.K := fieldRep q.p.a
  eff_have : fieldOps q.p.K
  · eff_apply effective_ops q.p.K q.p.a
  eff_have : decEqE q.p.K
  · eff_apply effective_decEq q.p.K q.p.a input.1 q.p.hr
    eff
  eff_have : getE q.p.a
  · eff_apply effective_read q.p.K q.p.a [0] _ (gen q.p.a)
    eff
  eff_have : enumerate q.p.K
  · eff_apply effective_enumeration q.p.K q.p.a input.1 q.p.hgen q.p.hr <;> eff
  eff_have : enumField q.p.K
  · unfold enumField
    eff_split
    · eff
    eff_split <;> eff
  eff_have : getE (q.z : q.p.K)
  · eff_apply effective_read q.p.K q.p.a input.2.1 _ q.hr
    eff
  eff_have : getE q.p.F
  · eff_apply effective_read_series q.p.K q.p.a input.2.2.1 _ q.p.hf
    eff
  eff_have : getE q.p.G
  · eff_apply effective_read_series q.p.K q.p.a input.2.2.2 _ q.p.hg
    eff
  let F := nonzeroSeries q.p.F
  let G := nonzeroSeries q.p.G
  eff_have : getE F
  · unfold F nonzeroSeries
    eff
  eff_have : getE G
  · unfold G nonzeroSeries
    eff
  eff_obtain f hf := effective_write_series q.p.K q.p.a F
  · eff
  eff_obtain g hg := effective_write_series q.p.K q.p.a G
  · eff
  let w := autoStep input.1 1
  eff_have : getE w
  · unfold w autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  let u : QuotientInput := (input.1,input.2.1,f,g)
  obtain ⟨s,hs,k,y,hy,hi,hind,hev⟩ := pairCoordinates_correct (u := u)
    q.p.hgen q.p.ha q.p.hr hf hg (nonzeroSeries_ne _) (nonzeroSeries_ne _)
  eff_obtain t ht := can_pair_coordinates u ⟨s,hs⟩
  · unfold u
    eff
  have hst : s = t := Part.some_inj.mp (hs.symm.trans ht)
  subst s
  have hk : t.1.2.length = k := by simpa using congrArg List.length hy
  subst k
  eff_have : getE (fun i => (y i : q.p.K))
  · eff_intro i
    have ht' : (y i : q.p.K) = Rational.eval q.p.a (t.1.2.get i) := by
      have h := congrArg (fun l : List q.p.K => l[i.val]?) hy
      simpa [List.getElem?_eq_getElem,i.isLt] using h.symm
    rw [ht']
    eff_apply effective_rational_eval q.p.K q.p.a _ <;> eff
  eff_apply can_list_choose ℕ ℕ (PairCutSpec q extra) (List.range w)
  · eff
  eff_intro r hr
  let P := codedMerge t.1.2.length w r t.1.1 (t.2.take F.length) F (nonzeroSeries_ne _)
  let Q := codedMerge t.1.2.length w r t.1.1 (t.2.drop F.length) G (nonzeroSeries_ne _)
  eff_have : getE (torusEmbed P)
  · unfold P
    eff_apply effective_embeddedMerge q.p.K _ _ _ _ _ _ _ <;> eff
  eff_have : getE (torusEmbed Q)
  · unfold Q
    eff_apply effective_embeddedMerge q.p.K _ _ _ _ _ _ _ <;> eff
  eff_obtain c hc := hsolve (Fin t.1.2.length) q.p.K q.p.a input.1
    (fun i => (y i : q.p.K)) (q.z : q.p.K) (torusEmbed P) (torusEmbed Q)
    q.p.hgen q.p.ha q.p.hr (fun i => (y i).ne_zero) hind q.z rfl q.hz
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use (max (c.1+1) (c.2+1))
  · eff
  have hval (X : List (List q.p.K × q.p.K)) (m : ℕ) (hm : 1 ≤ m) :
      evalTermList (clearedTerms (decodedTerms X) 1 r) m = seriesValue (nonzeroSeries X) (w*m+r) := by
    rw [clearedTerms_eval _ _ _ _ hm,decodedTerms_eval,← automatic_step_eq q.p.hgen q.p.hr]
    exact nonzeroSeries_eval X _ (Nat.add_pos_left (Nat.mul_pos
      (autoStep_spec q.p.hgen q.p.hr Nat.zero_lt_one).1 hm) _)
  have hF : ∀ m ≥ 1, evalTermList (clearedTerms (decodedTerms q.p.F) 1 r) m =
      recurrenceEval ((Units.coeHom q.p.K).comp (basisCharacter y)) m P :=
    fun m hm => (hval _ m hm).trans (hev r m).1.symm
  have hG : ∀ m ≥ 1, evalTermList (clearedTerms (decodedTerms q.p.G) 1 r) m =
      recurrenceEval ((Units.coeHom q.p.K).comp (basisCharacter y)) m Q :=
    fun m hm => (hval _ m hm).trans (hev r m).2.symm
  have ha := division_transfer q.z y hi _ _ (reducedTerms_nodup _) (reducedTerms_nonzero _)
    P Q hF hG c.1 hc.1
  refine ⟨ha.mono (le_max_left _ _),fun h hs => simple_transfer q.z y hi _ _ r P Q hF hG
    (fun hG' => unit_content_of_simple _ hG' (fun t ht => (reducedTerms_nonzero _ t ht).2)
      (Nat.eq_zero_of_le_zero ((cleared_degree _ 1 r).trans_eq hs))) _ _ ha (hc.2 h)⟩

end
end Q474.Arithmetic.StackField
