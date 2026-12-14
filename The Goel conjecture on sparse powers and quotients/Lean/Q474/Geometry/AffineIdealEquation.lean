import Q474.Geometry.EffectiveGeometry
import Mathlib.RingTheory.LocalProperties.Basic

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Geometry
noncomputable section
attribute [local instance] effective_geometry

private theorem transfer_local_ideal_eq {R S : Type} [CommRing R] [CommRing S]
    (p : Ideal R) [p.IsPrime] [Algebra R S] [IsLocalization.AtPrime S p]
    (I J : Ideal R) (h : I.map (algebraMap R S) = J.map (algebraMap R S)) :
    I.map (algebraMap R (Localization.AtPrime p)) =
      J.map (algebraMap R (Localization.AtPrime p)) := by
  let e := IsLocalization.algEquiv p.primeCompl S (Localization.AtPrime p)
  have he : e.toRingEquiv.toRingHom.comp (algebraMap R S) =
      algebraMap R (Localization.AtPrime p) := RingHom.ext (fun a => e.commutes a)
  have h' := congrArg (Ideal.map e.toRingEquiv.toRingHom) h
  rwa [Ideal.map_map,Ideal.map_map,he] at h'

variable {X : Scheme.{0}}

theorem affine_germ_ideal_eq (V : X.affineOpens) (I J : Ideal Γ(X,V.val))
    (h : ∀ (x : X) (hx : x ∈ V.val),
      I.map (X.germOs V.val x hx) = J.map (X.germOs V.val x hx)) : I = J := by
  apply Ideal.eq_of_localization_maximal
  intro p hp
  let y : PrimeSpectrum Γ(X,V.val) := ⟨p,hp.isPrime⟩
  have hy : V.property.fromSpec y ∈ V.val := by
    change V.property.fromSpec y ∈ (V.val : Set X)
    rw [← V.property.range_fromSpec]
    exact Set.mem_range_self _
  exact @transfer_local_ideal_eq Γ(X,V.val) (X.presheaf.stalk (V.property.fromSpec y))
    _ _ y.asIdeal y.isPrime
    (X.presheaf.algebra_section_stalk (⟨V.property.fromSpec y,hy⟩ : V.val))
    (V.property.isLocalization_stalk' y hy) I J (h _ hy)

theorem affineIdealEquation_iff (V : X.affineOpens) (I J : X.IdealSheafData)
    (a b : Γ(X,V.val)) :
    I.ideal V * Ideal.span {a} = J.ideal V * Ideal.span {b} ↔
    ∀ (x : X) (hx : x ∈ V.val),
      I.stalk x * Ideal.span {X.germOs V.val x hx a} =
      J.stalk x * Ideal.span {X.germOs V.val x hx b} := by
  have eq (A : X.IdealSheafData) (c : Γ(X,V.val)) (x : X) (hx : x ∈ V.val) :
      Ideal.map (X.germOs V.val x hx) (A.ideal V * Ideal.span {c}) =
      A.stalk x * Ideal.span {X.germOs V.val x hx c} := by
    rw [Ideal.map_mul,A.map_germOs_ideal,Ideal.map_span,Set.image_singleton]
  constructor
  · intro h x hx
    rw [← eq I a x hx,← eq J b x hx,h]
  · intro h
    apply affine_germ_ideal_eq V
    intro x hx
    rw [eq,eq,h x hx]

theorem semi_affineIdealEquation :
    Can (EFIELD K, ESCH K Y, INPUT (V : Y.X.affineOpens) (I J : Y.X.IdealSheafData)
      (a b : Γ(Y.X,V.val)), semi (I.ideal V * Ideal.span {a} = J.ideal V * Ideal.span {b})) := by
  eff_intro' K Y V I J a b
  eff

end
end Q474.Geometry
