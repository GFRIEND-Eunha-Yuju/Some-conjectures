import LocalBase
import LocalFactor
import InertiaPlace
import BadPrimeCard

open NumberField Bridge434.Inertia
namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2000000

variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] (L : IntermediateField K E)
    {A : Type} [CommRing A]

theorem factor_test_base {R : Type} [CommRing R] [Algebra R A] [Algebra R L] (v : Ideal (𝓞 K)) (hv : v ≠ ⊥)
    (base : ∀ p : Ideal (𝓞 L), p.IsPrime → p.LiesOver v → ∀ r : R, integralAt p (algebraMap R L r))
    (φ : A →ₐ[R] L) (S : Set A) (hS : Algebra.adjoin R S = ⊤)
    (d : ℕ) (hd : 0 < d) (hdv : (d : 𝓞 K) ∈ v) (a : A → 𝓞 L)
    (ha : ∀ z ∈ S, (d : L) * φ z = (a z : L)) :
    (∃ (p : Ideal (𝓞 L)) (_ : p.IsPrime), p.LiesOver v ∧
      p.ramificationIdx (𝓞 K) = 1 ∧
      ∃! ψ : A →+* (localAlgebra (F := L) ℤ p),
        ∀ z, (ψ z : L) = φ z) ↔
    (∃ w : Ideal (𝓞 E), w.IsPrime ∧ w.LiesOver v ∧
      w.inertia Gal(E/K) ≤ L.fixingSubgroup ∧
      ∀ z ∈ S, ∃ t : 𝓞 L ⧸ Ideal.span {(d : 𝓞 L)},
        t ∉ Ideal.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 L)})) (w.under (𝓞 L)) ∧
        t * Ideal.Quotient.mk (Ideal.span {(d : 𝓞 L)}) (a z) = 0) := by
  rw [← exists_place_iff L v hv (fun p => ∀ z ∈ S,
    ∃ t : 𝓞 L ⧸ Ideal.span {(d : 𝓞 L)},
      t ∉ Ideal.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 L)})) p ∧
      t * Ideal.Quotient.mk (Ideal.span {(d : 𝓞 L)}) (a z) = 0)]
  refine exists_congr fun p => ?_
  have mem [p.LiesOver v] : (d : 𝓞 L) ∈ p := by
    have hp : (d : 𝓞 L) ∈ p := by
      rw [p.over_def v] at hdv
      simpa only [Ideal.mem_comap, map_natCast] using hdv
    exact hp
  have aux [hp : p.IsPrime] [hl : p.LiesOver v] := (extend_localized_base p φ (base p hp hl) hS).symm
  have test [hp : p.IsPrime] [hl : p.LiesOver v] (z : A) (hz : z ∈ S) :
      integralAt p (φ z) ↔ ∃ t : 𝓞 L ⧸ Ideal.span {(d : 𝓞 L)},
        t ∉ Ideal.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 L)})) p ∧
        t * Ideal.Quotient.mk (Ideal.span {(d : 𝓞 L)}) (a z) = 0 := by
    rw [← residue_clear_iff p (a z) _ mem]
    constructor
    · rintro ⟨s, hs, b, hb⟩
      refine ⟨s, hs, b, Subtype.ext ?_⟩
      change (s : L) * (a z : L) = ((d : 𝓞 L) : L) * (b : L)
      change (s : L) * φ z = (b : L) at hb
      rw [RingOfIntegers.coe_eq_algebraMap (d : 𝓞 L), map_natCast, ← ha z hz, ← hb, mul_left_comm]
    · rintro ⟨s, hs, b, hb⟩
      refine ⟨s, hs, b, mul_left_cancel₀ (show (d : L) ≠ 0 by exact_mod_cast hd.ne') ?_⟩
      rw [mul_left_comm, ha z hz]
      simpa using congrArg (fun y : 𝓞 L => (y : L)) hb
  constructor
  · rintro ⟨h, h₁, h₂, h₃⟩
    exact ⟨h, h₁, h₂, fun z hz => (test z hz).mp (aux.mp h₃ z hz)⟩
  · rintro ⟨h, h₁, h₂, h₃⟩
    exact ⟨h, h₁, h₂, aux.mpr (fun z hz => (test z hz).mpr (h₃ z hz))⟩

#print axioms factor_test_base
end Q478.External




