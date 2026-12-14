import Q474.Counter.FamilyDen
import Q474.Counter.GroundPlaces
import Q474.Decision.SIntegerCriterion

/-! Encode the original finite set of places by a positive rational
integer and transport the isolated place back to the input field. -/

open OAI.NumberTheory.Transcendence.Arith Q474.Decision Q474.Decision.FieldCode
open scoped Classical NumberField

namespace Q474.Counter

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {a : K} {rel : List Rational.Code} {p : FieldCode.Code}

noncomputable def placeDen (z : List Rational.Code × FieldCode.Code) : Part ℕ :=
  familyDen (z.1,[z.2])

theorem placeDen_partrec : Partrec placeDen :=
  familyDen_partrec.comp (Primrec.fst.pair
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to_comp

theorem placeDen_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (z : 𝓞 K) (hz : Represents a p (z : K)) (hz0 : z ≠ 0) :
    ∃ D, placeDen (rel,p) = Part.some D ∧ 0 < D ∧
      ∀ v : FinPlace K, v ∈ placeSupport z → v.valuation K (D : K) ≠ 1 := by
  have h : List.Forall₂ (Represents a) [p] [(z : K)] := .cons hz .nil
  obtain ⟨D,he,hd,hu⟩ := familyDen_correct hgen ha hr h (RingHom.id K)
  refine ⟨D,he,hd,?_⟩
  intro v hv hD
  have hunit : v.abv (z : K) = 1 :=
    (hu v hD _ List.mem_cons_self).2 (fun h => hz0 (Subtype.ext h))
  have heq : v.abv (z : K) = 1 ↔ v.valuation K (z : K) = 1 := by
    simpa using v.abv_eq_step_zpow_iff (z : K) 0
  have hv' : v.valuation K (algebraMap (𝓞 K) K z) = 1 := heq.mp hunit
  rw [v.valuation_of_algebraMap] at hv'
  exact ((v.intValuation_lt_one_iff_mem z).mpr hv).ne hv'

theorem descend_coded_place {D P : ℕ} (hD : 0 < D) (hdp : D ∣ P)
    (S : Set (FinPlace K)) (hS : ∀ v : FinPlace K, v ∈ S → v.valuation K (D : K) ≠ 1)
    (e : K ≃+* L) (T : Finset (FinPlace L)) (hT : ∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T)
    (v : FinPlace L) (hv : v ∉ T) :
    ∃ w : FinPlace K, w ∉ S ∧ ∀ x : K, v.valuation L (e x) = w.valuation K x := by
  let f := IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
    (NumberField.RingOfIntegers.mapRingEquiv e)
  obtain ⟨w,rfl⟩ := f.surjective v
  refine ⟨w,?_,valuation_equiv e w⟩
  intro hw
  have hn : (f w).valuation L (D : L) ≠ 1 := by
    rw [← map_natCast e D, valuation_equiv]
    exact hS w hw
  have hm := (mem_indexPlaces_iff_dvd ∅ D hD (f w)).mp
    ((mem_indexPlaces ∅ D hD (f w)).mpr ⟨hn,by simp⟩)
  exact hv (hT _ (hm.1.trans hdp))

theorem descend_coded_isolation {D P : ℕ} (hD : 0 < D) (hdp : D ∣ P)
    (S : Set (FinPlace K)) (hS : ∀ v : FinPlace K, v ∈ S → v.valuation K (D : K) ≠ 1)
    (e : K ≃+* L) (T : Finset (FinPlace L)) (hT : ∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T)
    {ι : Type} (m : ℕ) (z : ι → K) (i : ι)
    (h : ∃ v : FinPlace L, v ∉ T ∧ v.valuation L (m : L) = 1 ∧
      (placeOrder v L).ord (e (z i)) = 1 ∧ ∀ j, j ≠ i → (placeOrder v L).ord (e (z j)) = 0) :
    ∃ w : FinPlace K, w ∉ S ∧ w.valuation K (m : K) = 1 ∧
      (placeOrder w K).ord (z i) = 1 ∧ ∀ j, j ≠ i → (placeOrder w K).ord (z j) = 0 := by
  obtain ⟨v,hv,hm,hi,hj⟩ := h
  obtain ⟨w,hw,he⟩ := descend_coded_place hD hdp S hS e T hT v hv
  have ho (x : K) : (placeOrder v L).ord (e x) = (placeOrder w K).ord x :=
    congrArg (fun t => -WithZero.log t) (he x)
  refine ⟨w,hw,?_,?_,?_⟩
  · rwa [← he, map_natCast]
  · rwa [← ho]
  · intro j hji
    rw [← ho]
    exact hj j hji

end Q474.Counter
