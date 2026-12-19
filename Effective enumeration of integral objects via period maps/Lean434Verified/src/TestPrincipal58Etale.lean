import TestPrincipal58Log

/-! Multiplicities of the schematic inverse image on an étale cover.
There is no irreducibility assertion about a pulled-back boundary label. -/
noncomputable section
namespace Q478.Principal58
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.Vanish57
open scoped ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

/-- Stalk colength is unchanged under étale pullback, for any ideal and at
any point (also valid for infinite colength and arbitrary residue fields). -/
theorem etale_colength {S T : Scheme.{0}} (J : S.IdealSheafData) (p : T ⟶ S) [Etale p] (z : T) :
    (J.comap p).colength z = J.colength (p z) := by
  let R := S.presheaf.stalk (p z)
  let A := T.presheaf.stalk z
  let : Algebra R A := (p.stalkMap z).hom.toAlgebra
  have : IsLocalHom (algebraMap R A) := inferInstanceAs (IsLocalHom (p.stalkMap z).hom)
  have : Algebra.EssFiniteType R A := LocallyOfFiniteType.stalkMap p z
  have : Algebra.FormallyUnramified R A := FormallyUnramified.stalkMap p z
  have em : (IsLocalRing.maximalIdeal (S.Os (p z))).map (p.mapOs z) =
      IsLocalRing.maximalIdeal (T.Os z) := Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := A)
  have hf : (p.mapOs z).Flat := Flat.stalkMap p z
  have one : Module.length (T.Os z) (T.Os z ⧸ IsLocalRing.maximalIdeal (T.Os z)) = 1 := by
    rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
    exact (IsLocalRing.maximalIdeal.isMaximal (T.Os z)).1
  rw [colength, stalk_comap, hf.length_map, em, one, mul_one]
  rfl

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
    (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme)) {M : WeilDivisor Y.variety.scheme}
    {Z : Scheme.{0}} (p : Z ⟶ Y.variety.scheme) [IsFinite p] [Etale p]

/-- Works componentwise on the cover without assuming it integral,
Noetherian or connected. No new point orders or weights are chosen. -/
theorem lift_multiplicity (hc : ((pointIdeal x hx).comap Y.morphism).IsCartier)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) (F : PrimeDivisor Z) :
    0 ≤ lift p M F ∧ ((lift p M F).toNat : ℕ∞) =
      ((pointIdeal x hx).comap (p ≫ Y.morphism)).colength F.1 ∧
      (0 < lift p M F ↔ (p ≫ Y.morphism) F.1 = x) := by
  rw [Q478.Discrepancy56.lift_apply, Scheme.IdealSheafData.comap_comp, etale_colength,
    Scheme.Hom.comp_apply]
  exact multiplicity Y x hx hc (E := down p F) (m := M (down p F)) (hm (down p F))

#print axioms etale_colength
#print axioms lift_multiplicity
end Q478.Principal58
