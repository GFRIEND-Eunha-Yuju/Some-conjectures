import EtaleSection
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
namespace Q478.External

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem etale_over_closed_discrete {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) [Etale f] : DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨s, hs, hx⟩ := etale_scheme_section (K := k) f x (Subsingleton.elim _ _)
  haveI := etale_section_open f s hs
  have hr : Set.range s = {x} := by
    ext t
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subsingleton.elim y (closedPoint k)]
      exact hx
    · rintro (rfl : t = x)
      exact ⟨_, hx⟩
  rw [← hr]
  exact s.opensRange.2

theorem etale_geometric_finite {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] [QuasiCompact f]
    (p : Spec (CommRingCat.of k) ⟶ Y) :
    Finite {r : Spec (CommRingCat.of k) ⟶ X // r ≫ f = p} := by
  haveI := etale_over_closed_discrete (pullback.fst p f)
  haveI : Finite (pullback p f : Scheme.{0}) := finite_of_compact_of_discrete
  let s := fun r : {r : Spec (CommRingCat.of k) ⟶ X // r ≫ f = p} =>
    pullback.lift (𝟙 (Spec (CommRingCat.of k))) r.val
      ((Category.id_comp p).trans r.property.symm)
  apply Finite.of_injective (fun r => s r (closedPoint k))
  intro r t h
  have he : s r = s t := etale_section_ext (pullback.fst p f) (s r) (s t)
    (pullback.lift_fst ..) (pullback.lift_fst ..) h
  apply Subtype.ext
  exact (show r.val = s r ≫ pullback.snd p f from (pullback.lift_snd ..).symm).trans
    ((congrArg (fun u => u ≫ pullback.snd p f) he).trans (pullback.lift_snd ..))

#print axioms etale_geometric_finite
end Q478.External
