import TestPower60Separate
import TestThick60Restriction
import TestThick60Detect
import TestKodaira60Wall

/-! # A fixed nonzero obstruction on a smooth projective prime

The original connecting class has a common degree, survives every sufficiently
high closed thickening, and has a lift nonzero on an actual smooth projective
prime with its remaining simple normal crossings divisor. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58 Q478.Torsion59
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
    (x : X.scheme) (W : ComplexVariety) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme)
    [IsFinite p] [Etale p] (A : RationalWeilDivisor W.scheme) (M : WeilDivisor Y.variety.scheme)
    (u : ℚ) (i d : ℕ) {n : ℕ} (T : Fin n → Y.variety.scheme.IdealSheafData)

def Visible : Prop :=
  let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
  let I := (X.scheme.toSpecΓ x).asIdeal
  let N := divMod W hw (rounded A (lift p M) u)
  letI := N.scalar f.spSections
  i + 1 < d ∧ ∃ r : Γ(X.scheme, ⊤), r ≠ 0 ∧ r ∈ I ∧
    let z := N.smulEnd (f.spSections r)
    ∃ (reg : ∀ y, Function.Injective (z y)) (b : z.range.quotient.H i),
      let j := (i : ℤ)+1
      let a := (exact_quotient z reg).conn (i := (i : ℤ)) rfl b
      a ≠ 0 ∧ (∀ s : Γ(X.scheme, ⊤), s • a = 0 → s ∈ I) ∧
      (∀ c, (reduce z).H i c ≠ b) ∧
      (∀ (B : Type) [CommRing B] (σ : Γ(X.scheme, ⊤) →+* B), σ.Flat → I.map σ ≠ ⊤ →
        ((pullback.fst f (Sp.map σ)).map𝒪.unitMod N).H j a ≠ 0) ∧
      (∃ k : ℕ, 0 < k ∧ ∀ m ≥ k, ∀ {Z : Scheme.{0}} {l : Z ⟶ W.scheme}
        {g : Z ⟶ Sp (Γ(X.scheme, ⊤) ⧸ (I ^ m))},
        IsPullback l g f (Sp.map (Ideal.Quotient.mk (I ^ m))) → (l.map𝒪.unitMod N).H j a ≠ 0) ∧
      ∃ (R : WeilDivisor W.scheme) (F : PrimeDivisor W.scheme) (v : ℚ),
        u < v ∧ 0 < lift p M F ∧ window A (lift p M) R v ∧ ties A (lift p M) R v F = 1 ∧
        (∀ G, lift p M G = 0 → R G = rounded A (lift p M) u G) ∧
        Geometry Y x W p M T R F ∧
        ∃ (l : ∀ G, R G ≤ rounded A (lift p M) u G) (c : (divMod W hw R).H j),
          (inc W hw (rounded A (lift p M) u) R l).H j c = a ∧
          let e := embed R (R - Finsupp.single F 1)
          (e.map𝒪.unitMod (divMod W hw R)).H j c ≠ 0

variable [IsProjective Y.morphism] (hx : IsClosed ({x} : Set X.scheme))
    (hg : genericPoint X.scheme ≠ x) (dim : topologicalKrullDim X.scheme = d)
    (hs : W.structural = p ≫ Y.variety.structural) (snc : Y.variety.structural.SNC T)
    (off : ∀ E : PrimeDivisor Y.variety.scheme, (∀ k, E.1 ∉ (T k).support) → M E = 0)
    (atx : ∀ E : PrimeDivisor Y.variety.scheme, 0 < M E → Y.morphism E.1 = x)
include hx hg dim hs snc off atx in
theorem visible (h : Common Y x W hw p A M u i) : Visible Y x W hw p A M u i d T := by
  have := snc.smooth
  have : Smooth W.structural := by rw [hs]; infer_instance
  obtain ⟨r,hr,mem,reg,b,ha,ann,fail,flat,⟨k,hk,thick⟩,R,F,v,hv,hF,win,eq,same,l,c,lifted,nonzero⟩ := h
  have geo := geometry Y x hx W p hs snc M off atx R F hF
  refine ⟨?_,r,hr,mem,reg,b,ha,ann,fail,flat,⟨k,hk,?_⟩,R,F,v,hv,hF,win,
    (tie_spec win F).2.1.mpr eq,same,geo,l,c,lifted,?_⟩
  · by_contra! le
    have small := Kodaira60.div_vanishing Y hg dim W hw p hs (rounded A (lift p M) u) le
    rw [Nat.cast_add,Nat.cast_one] at small
    exact ha (Subsingleton.elim _ _)
  · intro m hm Z a g sq
    exact (thick_nonzero_iff _ _ _ sq _ _).mpr (thick m hm)
  · exact (prime_restriction_nonzero_iff W hw R F _ (prime_range R F) _ c).mpr nonzero

#print axioms Visible
#print axioms visible
end Q478.Power60
