import ZeroJoinChart
open AlgebraicGeometry CategoryTheory Bridge434.Cech
namespace ZeroJoin
variable {S : Scheme.{0}} {D : Atlas S} {U A B : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)

theorem Chart.generate_over (R : Type) [CommRing R] [Algebra R U] :
    Algebra.adjoin R {a | a ∈ List.ofFn T.l} = ⊤ := by
  have h : Subring.closure (Set.range T.l) ≤
      (Algebra.adjoin R {a | a ∈ List.ofFn T.l}).toSubring := by
    apply Subring.closure_le.mpr
    intro a ha
    exact Algebra.subset_adjoin (List.mem_ofFn.mpr ha)
  rw [T.generate] at h
  exact top_unique fun a _ => h (show a ∈ (⊤ : Subring U) from trivial)

#print axioms Chart.generate_over
end ZeroJoin
