import TestPrincipal58Point
import TestVanish57Boundary
import TestCone55Forms

/-! The order of the schematic point ideal is a *minimum* on actual sections
of the affine base.  The generator can depend on the point of the source. -/
noncomputable section
namespace Q478.Principal58
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.TheoremSeven.Cone55 Q478.Vanish57
open scoped nonZeroDivisors ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

section Affine
variable {X B : Scheme.{0}} [IsAffine X] (x : X) (hx : IsClosed ({x} : Set X)) (f : B ⟶ X)

lemma pointIdeal_map (y : B) :
    ((pointIdeal x hx).comap f).stalk y =
      (X.toSpecΓ x).asIdeal.map ((B.germOs ⊤ y trivial).comp f.appTop.hom) := by
  have e : centre x = pointIdeal x hx := congrArg vanishingIdeal
    (TopologicalSpace.Closeds.ext hx.closure_eq)
  rw [← e, centre_map x hx f y]

/-- A generator of the Cartier stalk can be chosen from the original
maximal ideal, even though an arbitrary linear combination upstairs
need not itself descend. -/
theorem point_generator (hc : ((pointIdeal x hx).comap f).IsCartier) (y : B) :
    ∃ s : Γ(X, ⊤), s ≠ 0 ∧ x ∉ X.basicOpen s ∧
      ((pointIdeal x hx).comap f).stalk y = Ideal.span {B.germOs ⊤ y trivial (f.appTop s)} := by
  let m := (X.toSpecΓ x).asIdeal
  let φ := (B.germOs ⊤ y trivial).comp f.appTop.hom
  let J := fun s : m ↦ Ideal.span {φ s.val}
  have e : (⨆ s, J s) = ((pointIdeal x hx).comap f).stalk y := by
    rw [pointIdeal_map, show J = (fun s : m ↦ Ideal.span {φ s.val}) from rfl,
      ← Ideal.span_range_eq_iSup]
    change Ideal.span (range fun s : m ↦ φ s.val) = Ideal.span (φ '' (m : Set Γ(X, ⊤)))
    congr 1
    ext b
    exact ⟨fun ⟨s, h⟩ ↦ ⟨s.val, s.property, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩⟩
  obtain ⟨s, hs⟩ := (hc.principal y).le_of_iSup J e
  have hn : φ s.val ≠ 0 := nonZeroDivisors.ne_zero ((hc.principal y).of_le_span hs)
  exact ⟨s.val, fun h ↦ hn (by rw [h, map_zero]), (toSpec_mem _ _).mp s.property,
    le_antisymm hs ((le_iSup J s).trans e.le)⟩
end Affine

variable (Y : ComplexVariety)

private lemma ord_section (E : PrimeDivisor Y.scheme) (t : Γ(Y.scheme, ⊤)) (ht : t ≠ 0) :
    let n := Ring.ord (Y.scheme.Os E.1) (Y.scheme.germOs ⊤ E.1 trivial t)
    Y.scheme.ord (Y.scheme.germToFunctionField ⊤ t) E.1 = (n.toNat : ℤ) ∧ n ≠ ⊤ := by
  let a : Y.scheme.presheaf.stalk E.1 := Y.scheme.germOs ⊤ E.1 trivial t
  have e : algebraMap (Y.scheme.presheaf.stalk E.1) Y.scheme.functionField a =
      Y.scheme.germToFunctionField ⊤ t :=
    Y.scheme.algebraMap_germ_eq_germToFunctionField (show E.1 ∈ (⊤ : Y.scheme.Opens) from trivial) t
  have ha : a ≠ 0 := by
    intro h
    have ht' := (map_ne_zero_iff _ (Y.scheme.germToFunctionField_injective ⊤)).mpr ht
    exact ht' (e.symm.trans (by rw [h, map_zero]))
  have : Ring.KrullDimLE 1 (Y.scheme.presheaf.stalk E.1) := krullDimLE_of_coheight_le E.2.le
  exact ⟨(congrArg (fun b : Y.scheme.functionField ↦ Y.scheme.ord b E.1) e.symm).trans
      (ord_local Y E.1 E.2 ha),
    Ring.ord_ne_top (a := a) (mem_nonZeroDivisors_of_ne_zero ha)⟩

variable {X : Scheme.{0}} [IsAffine X] [IsIntegral X] (f : Y.scheme ⟶ X) [IsDominant f]
    (x : X) (hx : IsClosed ({x} : Set X))

/-- The minimum used in `JumpLoss` equals the finite colength at **every**
prime divisor, with neither a radical nor a change of model. -/
theorem point_order (hc : ((pointIdeal x hx).comap f).IsCartier) (E : PrimeDivisor Y.scheme) :
    IsLeast (ordersAt f x E) ((((pointIdeal x hx).comap f).colength E.1).toNat : ℤ) := by
  constructor
  · obtain ⟨s, hs, hm, hg⟩ := point_generator x hx f hc E.1
    refine ⟨s, hs, hm, ?_⟩
    rw [(ord_section Y E _ (pull_nonzero f s hs)).1, colength, hg]
    rfl
  · rintro _ ⟨s, hs, hm, rfl⟩
    obtain ⟨eo, hn⟩ := ord_section Y E _ (pull_nonzero f s hs)
    rw [eo, Int.ofNat_le]
    apply ENat.toNat_le_toNat _ hn
    rw [colength, Ring.ord, Module.length_quotient, Module.length_quotient]
    apply Order.coheight_anti
    rw [Ideal.span_le, singleton_subset_iff, pointIdeal_map]
    exact Ideal.mem_map_of_mem _ ((toSpec_mem _ _).mpr hm)

#print axioms pointIdeal_map
#print axioms point_generator
#print axioms ord_section
#print axioms point_order
end Q478.Principal58
