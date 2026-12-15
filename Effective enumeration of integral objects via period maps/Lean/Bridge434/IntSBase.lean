import IntEverywhere

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia

namespace Q478.External

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000

variable {K : Type} [Field K] [NumberField K]

def intSBase (s : List (𝓞 K)) : Subalgebra ℤ K where
  carrier := {x | ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) → integralAt v.asIdeal x}
  zero_mem' := fun v _ => (localAlgebra (F := K) ℤ v.asIdeal).zero_mem
  one_mem' := fun v _ => (localAlgebra (F := K) ℤ v.asIdeal).one_mem
  add_mem' := fun hx hy v h =>
    (localAlgebra (F := K) ℤ v.asIdeal).add_mem (hx v h) (hy v h)
  mul_mem' := fun hx hy v h =>
    (localAlgebra (F := K) ℤ v.asIdeal).mul_mem (hx v h) (hy v h)
  algebraMap_mem' := fun r v _ => (localAlgebra (F := K) ℤ v.asIdeal).algebraMap_mem r

theorem intSBase_integral (s : List (𝓞 K)) (v : FinPlace K)
    (hv : ¬ ∀ a ∈ s, a ∈ v.asIdeal) (L : Type) [Field L] [NumberField L] [Algebra K L]
    [Algebra (intSBase s) L] (hc : ∀ x : intSBase s, algebraMap (intSBase s) L x = algebraMap K L (x : K))
    (q : Ideal (𝓞 L)) (hq : q.IsPrime) (ho : q.LiesOver v.asIdeal) (r : intSBase s) :
    integralAt q (algebraMap (intSBase s) L r) := by
  let w : FinPlace L := ⟨q, hq, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q⟩
  rw [hc]
  apply (int_at_abv w _).mpr
  apply (int_at_under w _).mp
  change integralAt (q.under (𝓞 K)) (r : K)
  rw [← q.over_def v.asIdeal]
  exact r.property v hv

theorem can_int_s_base :
    Can (ALL (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
      [Algebra K E] [IsGalois K E], nfData K ⟶ₑ nfData E ⟶ₑ
      ALL (_ : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ)), INPUT s : List (𝓞 K),
      INPUT m : ℕ, ALL (L : Fin (m + 1) → IntermediateField K E), INPUT b : Fin (m + 1) → List E,
      ALL (_ : ∀ j, IntermediateField.adjoin K {x | x ∈ b j} = L j)
        (A : Fin (m + 1) → Type) [∀ j, CommRing (A j)]
        [∀ j, Algebra (intSBase s) (A j)] [∀ j, Algebra (intSBase s) (L j)]
        (_ : ∀ j, ∀ x : intSBase s, algebraMap (intSBase s) (L j) x = algebraMap K (L j) (x : K))
        (φ : ∀ j, A j →ₐ[intSBase s] (L j)) (S : ∀ j, List (A j))
        (_ : ∀ j, Algebra.adjoin (intSBase s) {z | z ∈ S j} = ⊤),
      getE (fun j => (S j).map (fun z => algebraMap (L j) E (φ j z))) ⟶ₑ
      getE (∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
        ∃ j : Fin (m + 1), ∃ (q : Ideal (𝓞 (L j))) (_ : q.IsPrime),
          q.LiesOver v.asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
          ∃! ψ : A j →+* (localAlgebra (F := L j) ℤ q),
            ∀ z, (ψ z : L j) = φ j z)) := by

  eff_intro K E _ _ _ _ hK hE hi s m L b hb A _ _ _ hc φ S hS hx
  eff_apply can_int_everywhere K E hi s m L b hb A (intSBase s)
    (fun v hv j => intSBase_integral s v hv (L j) (hc j)) φ S hS
  all_goals eff

#print axioms intSBase_integral
#print axioms can_int_s_base
end Q478.External

