import Q474.Arithmetic.Evaluation
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.RingTheory.Polynomial.Basic

/-! Interchange the polynomial variable and the group algebra. -/
namespace Q474.Arithmetic
open MonoidAlgebra
noncomputable section
variable {K Γ : Type*} [Field K] [CommGroup Γ]

def expandTime : MonoidAlgebra (Polynomial K) Γ →+* Polynomial (MonoidAlgebra K Γ) :=
  liftNCRingHom (Polynomial.mapRingHom singleOneRingHom)
    (Polynomial.C.toMonoidHom.comp (of K Γ)) (fun _ _ => mul_comm _ _)

def packTime : Polynomial (MonoidAlgebra K Γ) →+* MonoidAlgebra (Polynomial K) Γ :=
  Polynomial.eval₂RingHom (mapRingHom Γ Polynomial.C) (single 1 Polynomial.X)

theorem expandTime_single (g : Γ) (c : Polynomial K) :
    expandTime (single g c) =
      Polynomial.map singleOneRingHom c * Polynomial.C (single g 1) := by
  unfold expandTime
  erw [liftNCRingHom_single]
  rfl

theorem expandTime_constant (P : MonoidAlgebra K Γ) :
    expandTime (mapRingHom Γ Polynomial.C P) = Polynomial.C P := by
  refine MonoidAlgebra.induction_linear (motive := fun a : MonoidAlgebra K Γ =>
    expandTime (mapRingHom Γ Polynomial.C a) = Polynomial.C a) P ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, map_add]
  intro g c
  rw [mapRingHom_single, expandTime_single, Polynomial.map_C, ← map_mul]
  change Polynomial.C (single (1 : Γ) c * single g 1) = _
  rw [single_mul_single, one_mul, mul_one]

theorem expandTime_coeff (c : Polynomial K) :
    expandTime (single (1 : Γ) c) =
      Polynomial.map (singleOneRingHom (M := Γ)) c := by
  rw [expandTime_single, show single (1 : Γ) (1 : K) = 1 from rfl, map_one, mul_one]

theorem packTime_constant (P : MonoidAlgebra K Γ) :
    packTime (Polynomial.C P) = mapRingHom Γ Polynomial.C P := by
  rw [packTime, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

theorem packTime_X : packTime Polynomial.X = single (1 : Γ) (Polynomial.X : Polynomial K) := by
  rw [packTime, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

def timeEquiv : MonoidAlgebra (Polynomial K) Γ ≃+* Polynomial (MonoidAlgebra K Γ) :=
  RingEquiv.ofRingHom expandTime packTime (by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, packTime_constant, expandTime_constant, RingHom.id_apply]
    · rw [RingHom.comp_apply, packTime_X, expandTime_coeff, Polynomial.map_X, RingHom.id_apply])
    (by
      apply MonoidAlgebra.ringHom_ext
      · intro c
        have he : (packTime (Γ := Γ) (K := K)).comp
            (Polynomial.mapRingHom singleOneRingHom) = singleOneRingHom := by
          apply Polynomial.ringHom_ext
          · intro a
            rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, packTime_constant]
            exact mapRingHom_single Polynomial.C 1 a
          · rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, packTime_X]
            rfl
        rw [RingHom.comp_apply, expandTime_coeff, RingHom.id_apply]
        exact DFunLike.congr_fun he c
      · intro g
        rw [RingHom.comp_apply, expandTime_single, Polynomial.map_one, one_mul,
          packTime_constant, mapRingHom_single, map_one, RingHom.id_apply])

theorem constant_prime {P : MonoidAlgebra K Γ} (h : Prime P) :
    Prime (mapRingHom Γ Polynomial.C P) := by
  apply (MulEquiv.prime_iff (timeEquiv (Γ := Γ) (K := K))).mp
  change Prime (expandTime (mapRingHom Γ Polynomial.C P))
  rw [expandTime_constant]
  exact Polynomial.prime_C_iff.mpr h

theorem constant_specialize (t : K) (P : MonoidAlgebra K Γ) :
    mapRingHom Γ (Polynomial.evalRingHom t) (mapRingHom Γ Polynomial.C P) = P := by
  ext g
  simp only [coeff_mapRingHom, Polynomial.coe_evalRingHom, Polynomial.eval_C]

theorem constant_not_associated {P Q : MonoidAlgebra K Γ} (h : ¬ Associated P Q) :
    ¬ Associated (mapRingHom Γ Polynomial.C P) (mapRingHom Γ Polynomial.C Q) := by
  intro ha
  have hh := Associated.map (mapRingHom Γ (Polynomial.evalRingHom (0 : K))) ha
  exact h (by rwa [constant_specialize, constant_specialize] at hh)

theorem constant_not_dvd_time {P : MonoidAlgebra K Γ} (h : Prime P) :
    ¬ mapRingHom Γ Polynomial.C P ∣ single (1 : Γ) Polynomial.X := by
  intro hd
  have he := map_dvd (mapRingHom Γ (Polynomial.evalRingHom (1 : K))) hd
  rw [constant_specialize, mapRingHom_single, Polynomial.coe_evalRingHom, Polynomial.eval_X] at he
  exact h.not_dvd_one he

theorem constant_family {ι : Type*} (p : ι → MonoidAlgebra K Γ) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j)) :
    (∀ i, Prime (mapRingHom Γ Polynomial.C (p i))) ∧
    (∀ i j, i ≠ j → ¬ Associated (mapRingHom Γ Polynomial.C (p i))
      (mapRingHom Γ Polynomial.C (p j))) ∧
    ∀ i, ¬ mapRingHom Γ Polynomial.C (p i) ∣ single (1 : Γ) Polynomial.X :=
  ⟨fun i => constant_prime (hp i), fun i j h => constant_not_associated (hd i j h),
    fun i => constant_not_dvd_time (hp i)⟩

theorem constant_support (P : MonoidAlgebra K Γ) :
    (mapRingHom Γ Polynomial.C P).coeff.support = P.coeff.support := by
  ext g
  simp only [Finsupp.mem_support_iff, coeff_mapRingHom, ne_eq, Polynomial.C_eq_zero]

theorem constant_eval (χ : Γ →* K) (m : ℕ) (P : MonoidAlgebra K Γ) :
    recurrenceEval χ m (mapRingHom Γ Polynomial.C P) =
      orbitEval (RingHom.id K) χ m P := by
  rw [recurrence_expansion, constant_support, orbitEval_expansion]
  simp only [coeff_mapRingHom, Polynomial.eval_C, RingHom.id_apply]

end
end Q474.Arithmetic
