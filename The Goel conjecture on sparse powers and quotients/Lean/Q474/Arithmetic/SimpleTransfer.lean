import Q474.Arithmetic.DivisionTransfer
import Q474.Arithmetic.TorusQuotientCut
import Q474.Counter.TorusSupport

namespace Q474.Arithmetic.StackField
open MonoidAlgebra Q474.Decision Q474.Decision.FieldCode Q474.Geometry
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
local notation "Λ" => Multiplicative (Fin k → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

theorem model_from_tail (χ : Λ →* Kˣ) (hi : Function.Injective χ)
    (u : χ.range →* Λ) (he : χ.comp u = χ.range.subtype)
    (L : List (K × Polynomial K)) (hd : (L.map Prod.fst).Nodup)
    (hn : ∀ t ∈ L, t.1 ≠ 0 ∧ t.2 ≠ 0) (P : R)
    (hf : ∀ m ≥ 1, evalTermList L m = recurrenceEval ((Units.coeHom K).comp χ) m P) :
    ∃ T, Models χ.range.subtype L T ∧ mapDomainRingHom (Polynomial K) u T = P := by
  have hb : ∀ t ∈ L, ∃ γ : χ.range, (χ.range.subtype γ : K) = t.1 := by
    intro t ht
    obtain ⟨γ,_,hγ⟩ := recovered_bases χ P L hd hn 1 hf
      (coefficients t.2.coeff (t.2.natDegree + 1),t.1) (List.mem_map.mpr ⟨t,ht,rfl⟩)
    exact ⟨⟨χ γ,γ,rfl⟩,hγ⟩
  obtain ⟨T,hT⟩ := model_exists χ.range.subtype L hd (fun t ht => (hn t ht).2) hb
  refine ⟨T,hT,recurrence_eq_of_tail ((Units.coeHom K).comp χ)
    (fun _ _ h => hi (Units.ext h)) _ _ 1 ?_⟩
  intro m hm
  have hcomp : ((Units.coeHom K).comp χ).comp u = (Units.coeHom K).comp χ.range.subtype :=
    by rw [← he]; rfl
  rw [eval_embedding,hcomp,← hT.1,hf m hm]

set_option maxHeartbeats 2600000 in
theorem simple_transfer (z : 𝓞 K) (y : Fin k → Kˣ) (hi : Function.Injective (basisCharacter y))
    (F G : List (K × Polynomial K)) (r : ℕ) (P Q : R)
    (hf : ∀ m ≥ 1, evalTermList (clearedTerms F 1 r) m =
      recurrenceEval ((Units.coeHom K).comp (basisCharacter y)) m P)
    (he : ∀ m ≥ 1, evalTermList (clearedTerms G 1 r) m =
      recurrenceEval ((Units.coeHom K).comp (basisCharacter y)) m Q)
    (hs : clearedTerms G 1 r ≠ [] → IsUnit (monicContent (clearedTerms G 1 r)))
    (A B : ℕ) (ha : PairClassCut z (clearedTerms F 1 r) (clearedTerms G 1 r) A)
    (hb : torusEmbed Q ≠ 0 → TorusQuotientCut (fun i => (y i : K))
      (fun i => (y i).ne_zero) (torusEmbed P) (torusEmbed Q) B) :
    ∀ M ≥ max A (B + 1), ClassCuts (placeSupport z) F G r M := by
  intro M hM
  obtain ⟨hA,hB⟩ := max_le_iff.mp hM
  obtain ⟨u,hu,hue⟩ := range_coordinates (basisCharacter y) hi
  obtain ⟨P',hp,hp'⟩ := model_from_tail _ hi u hue _ (reducedTerms_nodup _)
    (reducedTerms_nonzero _) P hf
  obtain ⟨Q',hq,hq'⟩ := model_from_tail _ hi u hue _ (reducedTerms_nodup _)
    (reducedTerms_nonzero _) Q he
  refine ⟨_,subgroup_unique u hu,P',Q',hp,hq,?_,?_,?_⟩
  · intro hn m hm
    rw [← hq.1]
    exact ha.2.1 (mt (model_zero_iff hq).mpr hn) m (hA.trans hm)
  · intro hn m hm
    exact (simple_nondivision hp hq (fun t ht => (reducedTerms_nonzero _ t ht).2)
      hs ha.2.2 hn m hm).trans_le hA
  · intro hn T ht γ hγ v hv hval m hm
    apply lt_of_not_ge
    intro hm'
    have hpos := ha.1.trans (hA.trans hm')
    have hne : torusEmbed Q ≠ 0 := by
      intro h
      apply ha.2.1 (mt (model_zero_iff hq).mpr hn) m (hA.trans hm')
      rw [he m hpos, ← torusEmbed_eval (fun i => (y i : K))
        (fun i => (y i).ne_zero) _ (basisCharacter_value y) m hpos,h,map_zero]
    have heq : torusEmbed P = torusEmbed Q * torusEmbed (mapDomainRingHom (Polynomial K) u T) := by
      rw [← hp',ht,map_mul,hq',map_mul]
    have hc : ((Units.coeHom K).comp (basisCharacter y)).comp u =
        (Units.coeHom K).comp (basisCharacter y).range.subtype := by rw [← hue]; rfl
    obtain ⟨w,hw,hw'⟩ := Counter.torusEmbed_support_value (fun i => (y i : K))
      _ (basisCharacter_value y) _ _ (support_transfer u hu T hγ)
    apply (not_le_of_gt hval)
    rw [← hc,MonoidHom.comp_apply,hw']
    apply hb hne _ heq m (hB.trans hm') v _ w hw
    rw [torusEmbed_eval _ _ _ (basisCharacter_value y) m hpos,eval_embedding,hc]
    exact hm v hv

end
end Q474.Arithmetic.StackField
