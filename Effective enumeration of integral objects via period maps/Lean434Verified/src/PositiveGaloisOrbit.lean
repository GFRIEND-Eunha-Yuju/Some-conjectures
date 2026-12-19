import PositiveGaloisFinite
import PositiveGaloisProd

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith MvPolynomial
namespace Positive
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2600
set_option backward.isDefEq.respectTransparency false
variable (K : IntermediateField ℚ ℂ) [NumberField K] {k : ℕ}

def conjugates (p : MvPolynomial (Fin k) qbar) :=
  (conjugates_finite K p).toFinset

theorem mem_conjugates (p r : MvPolynomial (Fin k) qbar) :
    r ∈ conjugates K p ↔ ∃ σ : GK K, MvPolynomial.map σ.val.toRingHom p = r := by
  simp only [conjugates, Set.Finite.mem_toFinset, Set.mem_range]

theorem self_mem_conjugates (p : MvPolynomial (Fin k) qbar) : p ∈ conjugates K p := by
  refine (mem_conjugates K p p).mpr ⟨1, ?_⟩
  change MvPolynomial.map (RingHom.id qbar) p = p
  exact MvPolynomial.map_id p

theorem orbitProd_fixed (p : MvPolynomial (Fin k) qbar) (σ : GK K) :
    Polynomial.map (MvPolynomial.map σ.val.toRingHom) (orbitProd (conjugates K p)) =
      orbitProd (conjugates K p) := by
  let φ := MvPolynomial.map (σ := Fin k) σ.val.toRingHom
  have hi : Function.Injective φ := MvPolynomial.map_injective _ σ.val.injective
  have e : (conjugates K p).image φ = conjugates K p := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨τ, rfl⟩ := (mem_conjugates K p u).mp hu
      refine (mem_conjugates K p _).mpr ⟨σ * τ, ?_⟩
      unfold φ
      rw [MvPolynomial.map_map]
      rfl
    · exact (Finset.card_image_of_injective _ hi).ge
  unfold orbitProd
  simp only [Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  congr 1
  calc
    _ = ∏ r ∈ (conjugates K p).image φ, (Polynomial.X - Polynomial.C r) :=
      (Finset.prod_image hi.injOn).symm
    _ = _ := by rw [e]

#print axioms orbitProd_fixed
end
end Positive
