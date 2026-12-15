import ResidueExtension
import InertiaPlace
import BadPrimeCard

open NumberField Bridge434.Inertia
namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2000000

variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] (L : IntermediateField K E)
    {A : Type} [CommRing A]

theorem factor_test (v : Ideal (𝓞 K)) (hv : v ≠ ⊥)
    (φ : A →ₐ[ℤ] L) (S : Set A) (hS : Algebra.adjoin ℤ S = ⊤)
    (d : ℕ) (hd : 0 < d) (hdv : (d : 𝓞 K) ∈ v) (a : A → 𝓞 L)
    (ha : ∀ z ∈ S, (d : L) * φ z = (a z : L)) :
    (∃ (p : Ideal (𝓞 L)) (_ : p.IsPrime), p.LiesOver v ∧
      p.ramificationIdx (𝓞 K) = 1 ∧
      ∃! ψ : A →ₐ[ℤ] (localAlgebra (F := L) ℤ p),
        (localAlgebra (F := L) ℤ p).val.comp ψ = φ) ↔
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
  have aux [p.IsPrime] [p.LiesOver v] := extension_via_residues φ p (IsFractionRing.injective (𝓞 L) L)
      S hS (d : 𝓞 L) mem (by rw [map_natCast]; exact_mod_cast hd.ne') a
      (fun z hz => by rw [map_natCast]; exact ha z hz)
  constructor
  · rintro ⟨h, h₁, h₂, h₃⟩
    exact ⟨h, h₁, h₂, aux.mp h₃⟩
  · rintro ⟨h, h₁, h₂, h₃⟩
    exact ⟨h, h₁, h₂, aux.mpr h₃⟩

#print axioms factor_test
end Q478.External


