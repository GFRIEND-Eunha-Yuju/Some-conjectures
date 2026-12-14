import Q474.Arithmetic.ClassModel
import Q474.Arithmetic.CodedReport
import Q474.Counter.ExpandingBound
import Q474.Decision.PairBound
import Q474.Decision.DenominatorBound

/-! The three arithmetic bounds for a simple denominator. -/
namespace Q474.Arithmetic.StackField
open MonoidAlgebra Q474.Decision Q474.Decision.FieldCode NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {k : ℕ}

theorem unit_content_of_simple (G : List (K × Polynomial K)) (hG : G ≠ [])
    (hn : ∀ z ∈ G, z.2 ≠ 0) (hd : termDegree G = 0) : IsUnit (monicContent G) := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil G hG
  have hh := (dvd_monicContent_iff hG hn _).mp (dvd_refl _) z hz
  have hdeg := (Polynomial.natDegree_le_of_dvd hh (hn z hz)).trans (termDegree_le G z hz)
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hdeg.trans_eq hd))
  have hc : (monicContent G).coeff 0 ≠ 0 := by
    intro he'
    exact (monicContent_monic hG hn).ne_zero (he.trans (by rw [he',map_zero]))
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map Polynomial.C

theorem simple_nondivision {H : Subgroup Kˣ} {F G : List (K × Polynomial K)}
    {P Q : MonoidAlgebra (Polynomial K) H} (hf : Models H.subtype F P)
    (hg : Models H.subtype G Q) (hn : ∀ z ∈ G, z.2 ≠ 0)
    (hu : G ≠ [] → IsUnit (monicContent G))
    {S : Set (FinPlace K)} {M : ℕ} (hM : NondivisionBound S F G M) (hd : ¬ Q ∣ P) :
    ∀ m, Hits ((Units.coeHom K).comp H.subtype) S P Q m → m < M := by
  intro m hm
  have hq : Q ≠ 0 := fun h => hm.1 (by rw [h,map_zero])
  have hG := mt (model_zero_iff hg).mpr hq
  have hc : IsUnit (single (1 : H) (monicContent G)) := (hu hG).map singleOneRingHom
  have he : ¬ HasMultiplier F G (monicContent G) := by
    intro h
    exact hd (hc.dvd_mul_left.mp ((scalar_dvd_iff hf hg (monicContent_monic hG hn).ne_zero).mp h))
  apply hM he m
  · rw [hg.1]
    exact hm.1
  · rw [hf.1,hg.1]
    exact hm.2

set_option maxHeartbeats 1500000 in
theorem expanding_cut (S : Set (FinPlace K)) (y : Fin k → Kˣ)
    (hi : Function.Injective (basisCharacter y))
    (hind : ∀ a : Fin k → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, (y i : K) ^ a i) ^ m))
    {H : Subgroup Kˣ} (u : H →* Multiplicative (Fin k → ℤ)) (hu : Function.Injective u)
    (he : (basisCharacter y).comp u = H.subtype) (P Q : MonoidAlgebra (Polynomial K) H)
    [UniqueProds H] :
    ∃ B : ℕ, Q ≠ 0 → ∀ R, P = Q * R → ∀ γ ∈ R.coeff.support, ∀ v : FinPlace K, v ∉ S →
      1 < v.valuation K (H.subtype γ : K) →
      ∀ m, recurrenceEval ((Units.coeHom K).comp H.subtype) m R ∈ S.integer K → m < B := by
  classical
  by_cases hex : ∃ R, P = Q * R ∧ ∃ γ ∈ R.coeff.support, ∃ v : FinPlace K,
      v ∉ S ∧ 1 < v.valuation K (H.subtype γ : K)
  · obtain ⟨R,hR,γ,hγ,v,hv,hval⟩ := hex
    have hχ : Function.Injective ((Units.coeHom K).comp (basisCharacter y)) :=
      fun _ _ h => hi (Units.ext h)
    have he' : ((Units.coeHom K).comp (basisCharacter y)).comp u =
        (Units.coeHom K).comp H.subtype := by rw [← he]; rfl
    obtain ⟨B,hB⟩ := Counter.expanding_bound (fun j => (y j : K)) (fun j => (y j).ne_zero)
      hind _ (basisCharacter_value y) hχ _ _ (support_transfer u hu R hγ) S v hv
      (by rw [← MonoidHom.comp_apply,he']; exact hval)
    refine ⟨B,fun hQ T hT _ _ _ _ _ m hm => hB m ?_⟩
    have ht : R = T := mul_left_cancel₀ hQ (hR.symm.trans hT)
    rw [eval_embedding,he',ht]
    exact hm
  exact ⟨0,fun _ R hR γ hγ v hv hv' => (hex ⟨R,hR,γ,hγ,v,hv,hv'⟩).elim⟩

set_option maxHeartbeats 1600000 in
theorem simple_class_cuts {input : QuotientInput} (p : CodedPair.{0} input)
    (S : Set (FinPlace p.K)) (hS : S.Finite) (r : ℕ)
    (hs : clearedTerms (decodedTerms p.G) 1 r ≠ [] →
      IsUnit (monicContent (clearedTerms (decodedTerms p.G) 1 r))) :
    ∃ M : ℕ, ∀ N ≥ M, ClassCuts S (decodedTerms p.F) (decodedTerms p.G) r N := by
  obtain ⟨k,y,hi,hind,P,Q,hf,hg⟩ := cleared_lattice_models (decodedTerms p.F) (decodedTerms p.G) r
  obtain ⟨u,hu,he⟩ := range_coordinates (basisCharacter y) hi
  have hH := subgroup_unique u hu
  obtain ⟨B,hB⟩ := expanding_cut S y hi hind u hu he P Q
  obtain ⟨A,_,hA⟩ := pair_nondivision_bound p S hS r
  have hd : ∃ D : ℕ, Q ≠ 0 → ∀ m ≥ D,
      recurrenceEval ((Units.coeHom p.K).comp (basisCharacter y).range.subtype) m Q ≠ 0 := by
    by_cases h : Q = 0
    · exact ⟨0,fun hh => (hh h).elim⟩
    obtain ⟨D,_,hD⟩ := pair_denominator_bound p r (mt (model_zero_iff hg).mpr h)
    exact ⟨D,fun _ m hm => by rw [← hg.1]; exact hD m hm⟩
  obtain ⟨D,hD⟩ := hd
  refine ⟨max D (max A B),fun N hN => ?_⟩
  obtain ⟨hDN,hAB⟩ := max_le_iff.mp hN
  obtain ⟨hAN,hBN⟩ := max_le_iff.mp hAB
  refine ⟨_,hH,P,Q,hf,hg,fun h m hm => hD h _ (hDN.trans hm),?_,?_⟩
  · intro hn m hm
    exact (simple_nondivision hf hg (fun z hz => (reducedTerms_nonzero _ z hz).2)
      hs hA hn m hm).trans_le hAN
  · intro h R hR γ hγ v hv he' m hm
    exact (hB h R hR γ hγ v hv he' m hm).trans_le hBN

end Q474.Arithmetic.StackField
