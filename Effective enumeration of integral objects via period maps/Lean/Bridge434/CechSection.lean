import CechAway

namespace Bridge434.Cech
open Bridge434.Inertia

universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000
variable {R D F A : Type u} [CommRing R] [CommRing D] [Field F] [CommRing A]
  [Algebra D F] [Algebra R D] [Algebra R F] [IsScalarTower R D F] [Algebra R A]
  (φ : A →ₐ[R] F) (S : Finset A)

def integralLocus : Set (PrimeSpectrum D) :=
  {q | ∀ z ∈ S, integralAt q.asIdeal (φ z)}

theorem isOpen_integralLocus : IsOpen (integralLocus (D := D) φ S) := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  obtain ⟨s, hs, h⟩ := common_denominator φ q.asIdeal S hq
  refine ⟨(PrimeSpectrum.basicOpen s : Set (PrimeSpectrum D)), ?_,
    (PrimeSpectrum.basicOpen s).isOpen, hs⟩
  intro p hp z hz
  exact away_integral (h z hz) hp

def awayMap (s : D) : away D F s →ₐ[R] F := (away D F s).val.restrictScalars R

theorem section_iff (hS : Algebra.adjoin R (S : Set A) = ⊤) (s : D) :
    (∀ z ∈ S, φ z ∈ away D F s) ↔
    ∃! ψ : A →ₐ[R] (away D F s), (awayMap (F := F) (R := R) s).comp ψ = φ :=
  extend_iff φ ((away D F s).restrictScalars R) hS

theorem section_near (hS : Algebra.adjoin R (S : Set A) = ⊤)
    (q : PrimeSpectrum D) (hq : q ∈ integralLocus φ S)
    (t : D) (ht : t ∉ q.asIdeal) :
    ∃ s : D, s ∉ q.asIdeal ∧ t ∣ s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum D)) ⊆ integralLocus φ S ∧
      ∃! ψ : A →ₐ[R] (away D F s), (awayMap (F := F) (R := R) s).comp ψ = φ := by
  obtain ⟨u, hu, h⟩ := common_denominator φ q.asIdeal S hq
  have hs : ∀ z ∈ S, φ z ∈ away D F (u*t) :=
    fun z hz => away_mul (h z hz)
  refine ⟨u*t, q.isPrime.mul_notMem hu ht, dvd_mul_left t u, ?_,
    (section_iff φ S hS _).mp hs⟩
  intro p hp z hz
  exact away_integral (hs z hz) hp

#print axioms isOpen_integralLocus
#print axioms section_near
end
end Bridge434.Cech
