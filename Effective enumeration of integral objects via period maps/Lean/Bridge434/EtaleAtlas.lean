import EtaleScheme
import Mathlib.AlgebraicGeometry.PullbackCarrier

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q478.External

variable {D K : Type} [CommRing D] [IsDomain D] [IsLocalRing D]
    [IsIntegrallyClosed D] [Field K] [Algebra D K] [IsFractionRing D K] [IsAlgClosed K]
    {X Y : Scheme.{0}}

include K in
theorem etale_atlas_lift (f : X ⟶ Y) [Etale f] (p : Spec (CommRingCat.of D) ⟶ Y)
    (h : p (IsLocalRing.closedPoint D) ∈ Set.range f) :
    ∃ q : Spec (CommRingCat.of D) ⟶ X, q ≫ f = p := by
  have hm : IsLocalRing.closedPoint D ∈ Set.range (pullback.fst p f) := by
    rw [Scheme.Pullback.range_fst]
    exact h
  obtain ⟨x, hx⟩ := hm
  obtain ⟨s, hs, _⟩ := etale_scheme_section (K := K) (pullback.fst p f) x hx
  refine ⟨s ≫ pullback.snd p f, ?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs, Category.id_comp]

include K in
theorem etale_surjective_lift (f : X ⟶ Y) [Etale f] [Surjective f]
    (p : Spec (CommRingCat.of D) ⟶ Y) :
    ∃ q : Spec (CommRingCat.of D) ⟶ X, q ≫ f = p :=
  etale_atlas_lift (K := K) f p (f.surjective _)

#print axioms etale_surjective_lift
end Q478.External
