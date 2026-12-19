import TestPower60Bound

/-! Successive cuts or lifts on the original ambient divisor sheaves.  We record
actual cohomology classes and arrows, not just the dimensions of the groups. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

/-- Composition of the two pullbacks on the sheaves. Only the adjunction
units on stalks are used, not any cohomology base change assertion. -/
def flagEquiv {X Y Z : Scheme.{0}} (i : Y ⟶ X) (j : Z ⟶ Y)
    (N : ModSh.{0,0,0} X.𝒪) (q : ℤ) :
    ((j ≫ i).map𝒪.pullMod N).H q ≃+ (j.map𝒪.pullMod (i.map𝒪.pullMod N)).H q := by
  rw [Scheme.Hom.map𝒪_comp]
  let c := (j.map𝒪.unitMod (i.map𝒪.pullMod N)).topComp (i.map𝒪.unitMod N)
  have h : c.IsBC := fun z ↦
    (j.map𝒪.isBC_unitMod _ z).comp (i.map𝒪.isBC_unitMod N (j z))
  exact AddEquiv.ofBijective _ (c.fromPull.bijective_H (c.isBC_iff_bijective_fromPull.mp h) q)

variable {W : ComplexVariety} {hw : W.IsNormal} {Q : WeilDivisor W.scheme} {q : ℤ}
    {b : (divMod W hw Q).H q} {F : PrimeDivisor W.scheme}

/-- A path starts by restricting the specified class to the specified prime.
Each subsequent step *either* lifts along a prime inclusion, *or* restricts
to its Cartier cut; these have genuinely different targets. -/
inductive Route (b : (divMod W hw Q).H q) (F : PrimeDivisor W.scheme) :
    ∀ {Y : Scheme.{0}} (i : Y ⟶ W.scheme) (R : WeilDivisor W.scheme),
      (i.map𝒪.pullMod (divMod W hw R)).H q → Prop where
  | start (nz : ((embed Q (Q - Finsupp.single F 1)).map𝒪.unitMod (divMod W hw Q)).H q b ≠ 0) :
      Route b F (embed Q (Q - Finsupp.single F 1)) Q
        (((embed Q (Q - Finsupp.single F 1)).map𝒪.unitMod (divMod W hw Q)).H q b)
  | lower {Y : Scheme.{0}} {i : Y ⟶ W.scheme} {R : WeilDivisor W.scheme}
      {a : (i.map𝒪.pullMod (divMod W hw R)).H q} (prev : Route b F i R a)
      (G : PrimeDivisor W.scheme)
      {z : (i.map𝒪.pullMod (divMod W hw (R - Finsupp.single G 1))).H q}
      (nz : z ≠ 0)
      (eq : (i.map𝒪.pullHom (inc W hw R (R - Finsupp.single G 1) (drop_le R G))).H q z = a) :
      Route b F i (R - Finsupp.single G 1) z
  | cut {Y Z : Scheme.{0}} {i : Y ⟶ W.scheme} {R : WeilDivisor W.scheme}
      {a : (i.map𝒪.pullMod (divMod W hw R)).H q} (prev : Route b F i R a)
      (G : PrimeDivisor W.scheme) (j : Z ⟶ Y) [IsClosedImmersion j]
      (hj : j.ker = (centre G.1).comap i)
      {z : ((j ≫ i).map𝒪.pullMod (divMod W hw R)).H q} (nz : z ≠ 0)
      (eq : flagEquiv i j (divMod W hw R) q z =
        (j.map𝒪.unitMod (i.map𝒪.pullMod (divMod W hw R))).H q a) : Route b F (j ≫ i) R z

/-- The endpoint lies on the actual subscheme of the indicated ideal. -/
def Reached (b : (divMod W hw Q).H q) (F : PrimeDivisor W.scheme)
    (I : W.scheme.IdealSheafData) (R : WeilDivisor W.scheme) : Prop :=
  ∃ (Y : Scheme.{0}) (i : Y ⟶ W.scheme) (_ : IsClosedImmersion i), i.ker = I ∧
    ∃ a : (i.map𝒪.pullMod (divMod W hw R)).H q, a ≠ 0 ∧ Route b F i R a

variable {S : Finset (PrimeDivisor W.scheme)} {s : Set ↥S} {R : WeilDivisor W.scheme}


#print axioms flagEquiv
#print axioms Route
#print axioms Reached
end Q478.Power60
