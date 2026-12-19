import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Nullstellensatz
import OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open MvPolynomial

namespace Bridge434.Jac

theorem mem_patch_ideal_of_geometric {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {π : X ⟶ Sp K} (P : Patch π) (p : MvPolynomial (Fin P.n) K)
    (h : ∀ x : X.pt Ω, π.pt x = Sp.pt (algebraMap K Ω) → x.support ∈ P.U →
      aeval (P.ev x) p = 0) : p ∈ P.ideal := by
  have hv : p ∈ vanishingIdeal K (zeroLocus Ω P.ideal) := by
    apply mem_vanishingIdeal_iff.mpr
    intro v hv
    have hk : P.ideal ≤ RingHom.ker (aeval v) :=
      fun q hq => (mem_zeroLocus_iff.mp hv) q hq
    obtain ⟨x, hx, hu, rfl⟩ := (P.ideal_le_ker_iff v).mp hk
    exact h x hx hu
  rw [vanishingIdeal_zeroLocus_eq_radical] at hv
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hv
  change P.substitution (p ^ m) = 0 at hm
  rw [map_pow] at hm
  change P.substitution p = 0
  exact IsNilpotent.eq_zero ⟨m, hm⟩

end Bridge434.Jac
