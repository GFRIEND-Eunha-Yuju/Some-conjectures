import InertiaLocal
import ResidueTest

open Bridge434.Inertia
namespace Q478.External

variable {R A D F : Type} [CommRing R] [CommRing A] [CommRing D] [Field F]
    [Algebra R A] [Algebra R D] [Algebra D F] [Algebra R F] [IsScalarTower R D F]

theorem extension_via_residues (φ : A →ₐ[R] F) (p : Ideal D) [p.IsPrime]
    (inj : Function.Injective (algebraMap D F)) (S : Set A) (hS : Algebra.adjoin R S = ⊤)
    (d : D) (hd : d ∈ p) (hne : algebraMap D F d ≠ 0)
    (a : A → D) (ha : ∀ z ∈ S, algebraMap D F d * φ z = algebraMap D F (a z)) :
    (∃! ψ : A →ₐ[R] (localAlgebra (F := F) R p),
        (localAlgebra (F := F) R p).val.comp ψ = φ) ↔
    ∀ z ∈ S, ∃ t : D ⧸ Ideal.span {d},
      t ∉ Ideal.map (Ideal.Quotient.mk (Ideal.span {d})) p ∧
      t * Ideal.Quotient.mk (Ideal.span {d}) (a z) = 0 := by
  rw [← local_extend_iff φ p hS]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [← residue_clear_iff p (a z) d hd]
  constructor
  · rintro ⟨s, hs, b, hb⟩
    refine ⟨s, hs, b, inj ?_⟩
    rw [map_mul, map_mul, ← ha z hz, ← hb, mul_left_comm]
  · rintro ⟨s, hs, b, hb⟩
    refine ⟨s, hs, b, mul_left_cancel₀ hne ?_⟩
    rw [mul_left_comm, ha z hz, ← map_mul, hb, map_mul]

#print axioms extension_via_residues
end Q478.External

