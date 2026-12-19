import ArrowReduction
import HermiteStabilizer

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
namespace Q478.External
set_option synthInstance.maxSize 1500
set_option maxHeartbeats 1800000

theorem inertia_coordinates {p : Nat.Primes} (g : GQp p) (hg : g ∈ inertia p)
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]
    [Algebra.IsIntegral R S] [Algebra R (integers (Qpbar p))]
    [Algebra R (Qpbar p)] [IsScalarTower R (integers (Qpbar p)) (Qpbar p)]
    (φ ψ : S →ₐ[R] Qpbar p) (h : ∀ s, φ s = g (ψ s)) : φ = ψ := by
  letI : IsFractionRing (integers (Qpbar p)) (Qpbar p) :=
    (valuation_integers (K := Qpbar p)).isFractionRing
  letI : IsIntegrallyClosed (integers (Qpbar p)) :=
    (valuation_integers (K := Qpbar p)).isIntegrallyClosed
  apply arrow_reduction φ ψ (IsLocalRing.residue (integers (Qpbar p)))
    (fun x => g • x) (fun x => g x) _ _ h
  · intro x
    rw [IsLocalRing.ResidueField.residue_smul]
    exact mem_inertia.mp hg _
  · intro x
    rfl

#print axioms inertia_coordinates
end Q478.External
