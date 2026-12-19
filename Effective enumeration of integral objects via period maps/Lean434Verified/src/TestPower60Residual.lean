import TestPower60Bound

/-! # Residual SNC on a closed intersection of jumping primes

Disjointness concerns the two sets of prime labels, not their geometric loci.
We keep all unused jumping primes and all fractional primes on the same model. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry Q478.Principal58
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {W : ComplexVariety} {J B : WeilDivisor W.scheme} {Z : Scheme.{0}}

/-- The unused labels of `J` and the entire `B` form a single SNC family. -/
theorem residual_snc_all (snc : W.structural.SNC (centres (J.support ∪ B.support)))
    (disj : Disjoint J.support B.support) (s : Finset ↥J.support)
    (i : Z ⟶ W.scheme) [IsClosedImmersion i]
    (hi : i.ker = multiIdeal (centres J.support) (s : Set ↥J.support)) :
    (i ≫ W.structural).SNC (Sum.elim
      (fun F : {F : ↥J.support // F ∉ s} ↦ (centre F.val.val.1).comap i)
      (fun G : ↥B.support ↦ (centre G.val.1).comap i)) := by
  let S := J.support ∪ B.support
  let e : ↥J.support → ↥S := fun F ↦ ⟨F.val, Finset.mem_union_left _ F.property⟩
  let f : ↥B.support → ↥S := fun G ↦ ⟨G.val, Finset.mem_union_right _ G.property⟩
  have he : Function.Injective e := fun _ _ eq ↦
    Subtype.ext (congrArg (fun x : ↥S ↦ x.val) eq)
  have hf : Function.Injective f := fun _ _ eq ↦
    Subtype.ext (congrArg (fun x : ↥S ↦ x.val) eq)
  have ne (F : ↥J.support) (G : ↥B.support) : e F ≠ f G := by
    intro eq
    have val : F.val = G.val := congrArg Subtype.val eq
    exact Finset.disjoint_left.mp disj F.property (val.symm ▸ G.property)
  let U := {F : ↥J.support // F ∉ s}
  let m : U ⊕ ↥B.support → ↥S := Sum.elim (fun F ↦ e F.val) f
  have hm : Function.Injective m := Sum.elim_injective.mpr
    ⟨he.comp Subtype.val_injective, hf, fun (F : U) G ↦ ne F.val G⟩
  have avoid (a : ↥s) (b : U ⊕ ↥B.support) : e a.val ≠ m b := by
    cases b with
    | inl F => exact fun eq ↦ F.property (he eq ▸ a.property)
    | inr G => exact ne a.val G
  have h := snc.stratum_range (e := fun a : ↥s ↦ e a.val) (m := m)
    (he.comp Subtype.val_injective) hm avoid hi
  convert h using 1
  funext b
  cases b <;> rfl

/-- The fractional boundary by itself, on any model of the closed intersection. -/
theorem residual_snc (snc : W.structural.SNC (centres (J.support ∪ B.support)))
    (disj : Disjoint J.support B.support) (s : Finset ↥J.support)
    (i : Z ⟶ W.scheme) [IsClosedImmersion i]
    (hi : i.ker = multiIdeal (centres J.support) (s : Set ↥J.support)) :
    (i ≫ W.structural).SNC (fun G : ↥B.support ↦ (centre G.val.1).comap i) :=
  (residual_snc_all snc disj s i hi).restrict (e := Sum.inr) (fun _ _ eq ↦ Sum.inr.inj eq)

#check residual_snc_all
#check residual_snc
#print axioms residual_snc_all
#print axioms residual_snc
end Q478.Power60
