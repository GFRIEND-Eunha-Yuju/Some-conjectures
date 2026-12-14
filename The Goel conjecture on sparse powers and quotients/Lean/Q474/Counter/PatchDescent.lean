import Q474.Counter.GroundPlaces
import Q474.Counter.PatchTotal

open IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField
namespace Q474.Counter

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem descend_patch_prime {n H P m : ℕ} (e : K ≃+* L) (z : Fin n → K) (i : Fin n)
    (hH : 0 < H) (hd : H ∣ P) (hP : 0 < P) {T : Finset (FinPlace L)}
    (hT : ∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T)
    (h : ∃ v : FinPlace L, v ∉ T ∧ v.valuation L (m : L) = 1 ∧
      (placeOrder v L).ord (e (z i)) = 1 ∧
      ∀ j, j ≠ i → (placeOrder v L).ord (e (z j)) = 0) :
    ∃ w : FinPlace K, ¬ w.resPrime.val ∣ H ∧ w.valuation K (m : K) = 1 ∧
      (placeOrder w K).ord (z i) = 1 ∧ ∀ j, j ≠ i → (placeOrder w K).ord (z j) = 0 := by
  obtain ⟨v,hv,hm,hi,hj⟩ := h
  let a := HeightOneSpectrum.equivOfRingEquiv (NumberField.RingOfIntegers.mapRingEquiv e)
  obtain ⟨w,rfl⟩ := a.surjective v
  have ho (x : K) : (placeOrder (a w) L).ord (e x) = (placeOrder w K).ord x :=
    congrArg (fun t => -WithZero.log t) (valuation_equiv e w x)
  have hn (b : ℕ) : (a w).valuation L (b : L) = w.valuation K (b : K) := by
    simpa only [map_natCast] using valuation_equiv e w (b : K)
  refine ⟨w,?_,(hn m).symm.trans hm,(ho _).symm.trans hi,fun j h => (ho _).symm.trans (hj j h)⟩
  intro hw
  exact ((mem_indexPlaces ∅ H hH w).mp
    ((mem_indexPlaces_iff_dvd ∅ H hH w).mpr ⟨hw,Finset.notMem_empty _⟩)).1
      ((hn H).symm.trans (patch_unit_outside hP hd hT _ hv))

end Q474.Counter
