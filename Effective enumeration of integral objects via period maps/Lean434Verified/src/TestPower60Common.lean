import TestPower60Prime

/-! # The obstruction before and after a change of base
A single connecting class, flat comparison, detection in all sufficiently
thick canonical neighbourhoods, and a lift seen on one prime. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Principal58 Q478.Torsion59
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
    (x : X.scheme) (W : ComplexVariety) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme)
    [IsFinite p] [Etale p] (A : RationalWeilDivisor W.scheme) (M : WeilDivisor Y.variety.scheme)
    (u : ℚ) (i : ℕ)

def Common : Prop :=
  let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
  let I := (X.scheme.toSpecΓ x).asIdeal
  let N := divMod W hw (rounded A (lift p M) u)
  letI := N.scalar f.spSections
  ∃ r : Γ(X.scheme, ⊤), r ≠ 0 ∧ r ∈ I ∧
    let v := N.smulEnd (f.spSections r)
    ∃ (reg : ∀ z, Function.Injective (v z)) (b : v.range.quotient.H i),
      let j := (i : ℤ)+1
      let a := (exact_quotient v reg).conn (i := (i : ℤ)) rfl b
      a ≠ 0 ∧ (∀ s : Γ(X.scheme, ⊤), s • a = 0 → s ∈ I) ∧
      (∀ c, (reduce v).H i c ≠ b) ∧
      (∀ (B : Type) [CommRing B] (σ : Γ(X.scheme, ⊤) →+* B), σ.Flat → I.map σ ≠ ⊤ →
        ((pullback.fst f (Sp.map σ)).map𝒪.unitMod N).H j a ≠ 0) ∧
      (∃ n : ℕ, 0 < n ∧ ∀ m ≥ n, (multiples f N (I ^ m)).mkQ.H j a ≠ 0) ∧
      OnPrime W hw A (lift p M) u j a

theorem common [IsProjective Y.morphism] [Smooth Y.variety.structural]
    (hx : IsClosed ({x} : Set X.scheme)) (log : LogPoint Y x hx)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) (pos : ∀ E, 0 ≤ M E)
    (hstruct : W.structural = p ≫ Y.variety.structural)
    (h : Stable ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ) (X.scheme.toSpecΓ x).asIdeal
      (divMod W hw (rounded A (lift p M) u)) i) : Common Y x W hw p A M u i := by
  obtain ⟨r,hr,hi,reg,b,ha,ann,nonlift,flat⟩ := h
  refine ⟨r,hr,hi,reg,b,ha,ann,nonlift,flat,?_⟩
  exact prime_of_point Y x hx log M hm pos W hw p hstruct A u _ _ ann

/-- Use the actual rational pullback rather than an unrelated discrepancy. -/
theorem upstairs [IsProjective Y.morphism] [Smooth Y.variety.structural]
    (hx : IsClosed ({x} : Set X.scheme)) (log : LogPoint Y x hx)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) (pos : ∀ E, 0 ≤ M E)
    (hstruct : W.structural = p ≫ Y.variety.structural) (hX : X.IsNormal)
    (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    (KY : WeilDivisor Y.variety.scheme)
    (h : Stable ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ) (X.scheme.toSpecΓ x).asIdeal
      (divMod W hw (lift p (rounded (discrepancy hX K hQ Y KY) M u))) i) :
    letI := dominant p
    Common Y x W hw p (rationalize W.scheme (lift p KY) -
      pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ) M u i := by
  have := dominant p
  apply common Y x W hw p _ M u i hx log hm pos hstruct
  rw [rounded_etale Y.normal hw p hX Y.morphism _ hQ KY M u]
  exact h

#print axioms Common
#print axioms common
#print axioms upstairs
end Q478.Power60
