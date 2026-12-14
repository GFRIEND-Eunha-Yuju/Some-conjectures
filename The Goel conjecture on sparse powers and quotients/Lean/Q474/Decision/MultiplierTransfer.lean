import Q474.Decision.DenominatorBound
import Q474.Arithmetic.PrescribedTrial

namespace Q474.Decision.FieldCode

open Q474.Arithmetic Q474.Arithmetic.StackField MonoidAlgebra
variable {K : Type*} [Field K] [CharZero K]
  {H : Subgroup Kˣ} [UniqueProds H]
  {F G : List (K × Polynomial K)} {P Q : MonoidAlgebra (Polynomial K) H}

theorem monic_of_any_multiplier (hf : Models H.subtype F P) (hg : Models H.subtype G Q)
    (hG : G ≠ []) (hd : (G.map Prod.fst).Nodup)
    (hn : ∀ z ∈ G, z.1 ≠ 0 ∧ z.2 ≠ 0)
    (q : Polynomial K) (hq : q ≠ 0) (hx : HasMultiplier F G q) :
    HasMultiplier F G (monicContent G) := by
  classical
  let : NormalizedGCDMonoid (Polynomial K) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (Polynomial K)
  have hQ := mt (model_zero_iff hg).mp hG
  obtain ⟨D,he,hprim⟩ := primitive_part hQ
  have hdvd : D ∣ Q := by rw [he]; exact dvd_mul_left _ _
  have hs := (scalar_dvd_iff hf hg hq).mp hx
  obtain ⟨R,hR⟩ := cancel_primitive hprim q hq (hdvd.trans hs)
  refine content_to_multiplier H.subtype hG hd hn (P := P) (Q := Q)
    (fun m _ => hf.1 m) (fun m _ => hg.1 m) R ?_
  rw [hR, ← mul_assoc, ← he]

omit [UniqueProds H] [CharZero K] in
theorem model_coefficient (hg : Models H.subtype G Q) (hd : (G.map Prod.fst).Nodup)
    (z : K × Polynomial K) (hz : z ∈ G) : ∃ γ : H, Q.coeff γ = z.2 := by
  obtain ⟨γ,hγ,he⟩ := hg.2.2 z hz
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (hg.2.1 γ hγ)
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hz
  have hij : i = j := roots_injective G hd (by
    change (G.get i).1 = (G.get j).1
    rw [hi,hj]
    exact he)
  subst j
  exact ⟨γ, congrArg Prod.snd (hi.symm.trans hj)⟩

theorem merged_coefficient_witness (hf : Models H.subtype F P) (hg : Models H.subtype G Q)
    (hd : (G.map Prod.fst).Nodup) (hn : ∀ z ∈ G, z.1 ≠ 0 ∧ z.2 ≠ 0)
    (hx : HasMultiplier F G (monicContent G))
    (z : K × Polynomial K) (hz : z ∈ G) :
    ∃ L, MultiplierWitness F G z.2 L := by
  have hG : G ≠ [] := by rintro rfl; exact List.not_mem_nil hz
  have hQ := mt (model_zero_iff hg).mp hG
  have hk := fun t ht => (hn t ht).2
  have hs := (scalar_dvd_iff hf hg (monicContent_monic hG hk).ne_zero).mp hx
  obtain ⟨γ,hγ⟩ := model_coefficient hg hd z hz
  have he := (dvd_monicContent_iff hG hk _).mp (dvd_refl _) z hz
  apply bounded_multiplier hf hg hQ (hk _ hz)
  · rw [← hγ]
    exact coeff_natDegree_le Q γ
  · apply (scalar_dvd_iff hf hg (hk _ hz)).mpr
    obtain ⟨c,hc⟩ := he
    rw [hc, ← one_mul (1 : H), ← single_mul_single, mul_right_comm]
    exact dvd_mul_of_dvd_left hs _

theorem cleared_multiplier_test [NumberField K] (F G : List (K × Polynomial K)) (d r : ℕ)
    (h : clearedTerms G d r ≠ []) :
    let f := clearedTerms F d r
    let g := clearedTerms G d r
    ((∃ q : Polynomial K, q ≠ 0 ∧ HasMultiplier f g q) ↔ HasMultiplier f g (monicContent g)) ∧
      (HasMultiplier f g (monicContent g) → ∀ z ∈ g, ∃ L, MultiplierWitness f g z.2 L) := by
  obtain ⟨H,hH,P,Q,hf,hg⟩ := cleared_pair_models F G d r
  refine ⟨⟨?_, fun hm => ⟨_,(monicContent_monic h
    (fun z hz => (reducedTerms_nonzero _ z hz).2)).ne_zero,hm⟩⟩, ?_⟩
  · rintro ⟨q,hq,hx⟩
    exact monic_of_any_multiplier hf hg h (reducedTerms_nodup _)
      (reducedTerms_nonzero _) q hq hx
  · exact merged_coefficient_witness hf hg (reducedTerms_nodup _) (reducedTerms_nonzero _)

theorem pair_quotient_unique {input : QuotientInput} (p : CodedPair.{0} input)
    (r : ℕ) (h : clearedTerms (decodedTerms p.G) 1 r ≠ [])
    (A : ℕ → p.K) (R T : MonoidAlgebra (Polynomial p.K) p.Kˣ) (B C : ℕ)
    (hR : ∀ m ≥ B, A m = evalTermList (clearedTerms (decodedTerms p.G) 1 r) m *
        recurrenceEval (Units.coeHom p.K) m R)
    (hT : ∀ m ≥ C, A m = evalTermList (clearedTerms (decodedTerms p.G) 1 r) m *
        recurrenceEval (Units.coeHom p.K) m T) :
    R = T := by
  obtain ⟨M,_,hM⟩ := pair_denominator_bound p r h
  refine recurrence_eq_of_tail (Units.coeHom p.K) (fun _ _ e => Units.ext e)
    R T (max M (max B C)) ?_
  intro m hm
  apply mul_left_cancel₀ (hM m (by omega))
  exact (hR m (by omega)).symm.trans (hT m (by omega))

end Q474.Decision.FieldCode
