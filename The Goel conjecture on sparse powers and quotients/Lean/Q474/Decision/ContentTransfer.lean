import Q474.Arithmetic.RejectedClass
import Q474.Arithmetic.Content
import Q474.Decision.CoordinatePair

namespace Q474.Decision.FieldCode

open Q474.Arithmetic Q474.Arithmetic.StackField MonoidAlgebra
variable {K Γ : Type*} [Field K] [CommGroup Γ] {a : K}

/-- Terms with base zero affect only the first index. -/
theorem positive_series {L : List (List Code × Code)} {F : List (List K × K)}
    (h : SeriesRepresents a L F) :
    ∃ L' F', SeriesRepresents a L' F' ∧ (∀ t ∈ F', t.2 ≠ 0) ∧
      ∀ n : ℕ, 0 < n → seriesValue F n = seriesValue F' n := by
  unfold SeriesRepresents at h
  induction h with
  | nil => exact ⟨[], [], .nil, by simp, fun _ _ => rfl⟩
  | @cons x y xs ys hxy _ ih =>
    obtain ⟨L',F',h',hne,he⟩ := ih
    by_cases hz : y.2 = 0
    · refine ⟨L', F', h', hne, fun n hn => ?_⟩
      rw [← he n hn]
      simp [seriesValue, hz, zero_pow hn.ne']
    · refine ⟨x :: L', y :: F', .cons hxy h', ?_, fun n hn => ?_⟩
      · exact List.forall_mem_cons.mpr ⟨hz, hne⟩
      · simp only [seriesValue, List.map_cons, List.sum_cons]
        exact congrArg (_ + ·) (he n hn)

variable [CharZero K] [NormalizedGCDMonoid (Polynomial K)]

/-- The content of any group-algebra model divides the monic gcd read
from the merged input list. The model need only agree on the tail. -/
theorem content_divides_monic (χ : Γ →* Kˣ)
    {G : List (K × Polynomial K)} (hg : G ≠ []) (hd : (G.map Prod.fst).Nodup)
    (hn : ∀ z ∈ G, z.1 ≠ 0 ∧ z.2 ≠ 0)
    {Q : MonoidAlgebra (Polynomial K) Γ}
    (he : ∀ m ≥ 1, evalTermList G m = recurrenceEval ((Units.coeHom K).comp χ) m Q) :
    coefficientContent Q ∣ monicContent G := by
  let h := fun z hz => (hn z hz).1
  have heq : listAlgebra G h = mapDomainRingHom (Polynomial K) χ Q := by
    refine recurrence_eq_of_tail (Units.coeHom K) (fun _ _ e => Units.ext e) _ _ 1 ?_
    intro m hm
    rw [listAlgebra_eval, eval_embedding, he m hm]
  have hdvd := map_dvd (mapDomainRingHom (Polynomial K) χ)
    ((content_dvd_iff Q _).mp (dvd_refl (coefficientContent Q)))
  rw [← heq, embed_term, map_one, constant_dvd_iff] at hdvd
  apply (dvd_monicContent_iff hg (fun z hz => (hn z hz).2) _).mpr
  intro z hz
  have hp := hdvd (Units.mk0 z.1 (h z hz))
  rwa [listAlgebra_coeff G h hd z hz] at hp

theorem content_to_multiplier (χ : Γ →* Kˣ)
    {F G : List (K × Polynomial K)} (hg : G ≠ []) (hd : (G.map Prod.fst).Nodup)
    (hn : ∀ z ∈ G, z.1 ≠ 0 ∧ z.2 ≠ 0)
    {P Q : MonoidAlgebra (Polynomial K) Γ}
    (hf : ∀ m ≥ 1, evalTermList F m = recurrenceEval ((Units.coeHom K).comp χ) m P)
    (he : ∀ m ≥ 1, evalTermList G m = recurrenceEval ((Units.coeHom K).comp χ) m Q)
    (H : MonoidAlgebra (Polynomial K) Γ) (hH : single 1 (coefficientContent Q) * P = Q * H) :
    HasMultiplier F G (monicContent G) := by
  obtain ⟨c, hc⟩ := content_divides_monic χ hg hd hn he
  refine ⟨mapDomainRingHom (Polynomial K) χ (H * single 1 c), 1, fun m hm => ?_⟩
  rw [hf m hm, he m hm, eval_embedding]
  apply recurrence_multiplier
  rw [hc, ← one_mul (1 : Γ), ← single_mul_single, mul_right_comm, hH, mul_assoc, one_mul]

end Q474.Decision.FieldCode
