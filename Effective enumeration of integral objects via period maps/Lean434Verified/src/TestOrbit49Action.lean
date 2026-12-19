import TestOrbit49Centre
import TestProd49
import FiniteShrink

/-! # An equivariant projective modification dominating a given blowup

The original ideal has finite support; it need not be saturated. The only
extra points allowed in the new centre lie in the orbit of its support. -/
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive.Active.FiniteShrink Positive.Whole.Prod49
namespace Positive.Whole.IsolatedCentre
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [IsAlgClosed k] (D : Atlas (Sp k)) [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiCompact D.s]

/-- No invariance assumption on the finite set. -/
theorem orbit_centre (I : D.U.IdealSheafData) (he : (I.support : Set D.U).Finite)
    (hc : ∀ x ∈ I.support, IsClosed {x}) :
    ∃ K : D.U.IdealSheafData, I ∣ K ∧ (K.support : Set D.U) = orbit D I.support ∧
      K.comap D.s = K.comap D.t := by
  have : JacobsonSpace D.U := LocallyOfFiniteType.jacobsonSpace D.p
  have : JacobsonSpace D.R := LocallyOfFiniteType.jacobsonSpace (D.s ≫ D.p)
  have := Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified D.s
  have hfin : (orbit D I.support).Finite := (D.s.finite_preimage he).image _
  have hcl : ∀ x ∈ orbit D I.support, IsClosed {x} := by
    rintro _ ⟨r,hr,rfl⟩
    exact D.t.closePoints_subset_preimage_closedPoints (closed_arrow D.s r (hc _ hr))
  have hsat (r : D.R) : D.s r ∈ orbit D I.support ↔ D.t r ∈ orbit D I.support :=
    Set.ext_iff.mp (orbit_saturated D I.support) r
  obtain ⟨K,d,h,e⟩ := symmetrise D I hfin hcl (subset_orbit D _) hsat
  refine ⟨K,d,Set.Subset.antisymm h ?_,e⟩
  have hle : I.support ≤ K.support := by
    obtain ⟨J,rfl⟩ := d
    intro x hx
    rw [mem_support_iff_stalk_ne_top,stalk_mul]
    exact fun h ↦ (I.mem_support_iff_stalk_ne_top.mp hx)
      (eq_top_iff.mpr (h ▸ (Ideal.mul_le_left : I.stalk x * J.stalk x ≤ I.stalk x)))
  rintro _ ⟨r,hr,rfl⟩
  have hm : D.s r ∈ K.support := hle hr
  have m : r ∈ (K.comap D.s).support := by rw [support_comap]; exact hm
  rw [e,support_comap] at m
  exact m

variable {S X Y : Scheme.{0}} {B : Atlas S} [GroupoidLaws B] [QuasiCompact B.t]
    {a : X ⟶ B.U} {π : X ⟶ Sp k} [LocallyOfFiniteType π] [IsSeparated π]
    (A : AtlasAction B a π) (b : Sp k ⟶ S) (e : a ≫ B.p = π ≫ b)
    {O : X.Opens} (ho : A.Saturated O) (he : (O : Set X)ᶜ.Finite)
    (hc : ∀ x ∉ O, IsClosed {x}) (I : X.IdealSheafData) (hi : ∀ x ∈ O, x ∉ I.support)

include b e ho he hc hi in
theorem stable_multiple :
    ∃ K : X.IdealSheafData, I ∣ K ∧ (∀ x ∈ O, x ∉ K.support) ∧ A.StableCentre K := by
  let G := A.groupoid b e
  have : LocallyOfFiniteType G.p := inferInstanceAs (LocallyOfFiniteType π)
  have : QuasiCompact G.t := inferInstanceAs (QuasiCompact (pullback.snd B.t a))
  have sat : ∀ r : G.R, G.s r ∈ (O : Set X)ᶜ ↔ G.t r ∈ (O : Set X)ᶜ := by
    intro r
    apply not_congr
    change r ∈ A.act ⁻¹ᵁ O ↔ r ∈ pullback.snd B.t a ⁻¹ᵁ O
    rw [show A.act ⁻¹ᵁ O = _ from ho]
  have s : (I.support : Set X) ⊆ (O : Set X)ᶜ := fun x hm hx ↦ hi x hx hm
  obtain ⟨K,d,o,h⟩ := symmetrise G I he hc s sat
  exact ⟨K,d,fun x hx hm ↦ o hm hx,h⟩

include b e ho he hc hi in
/-- No smoothness of the blowup or finiteness of its exceptional fibres is asserted. -/
theorem dominate [IsAffine X] {q : Y ⟶ X} (hq : I.IsBlowup q) :
    ∃ (K : X.IdealSheafData), I ∣ K ∧ A.StableCentre K ∧ IsProjective K.π ∧
      IsIso (K.π ∣_ O) ∧ (∃! g : K.blowup ⟶ Y, g ≫ q = K.π) ∧
      ∃ C : AtlasAction B (K.π ≫ a) (K.π ≫ π), C.Equivariant A K.π := by
  obtain ⟨K,d,o,h⟩ := stable_multiple A b e ho he hc I hi
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsQuasiProjective (𝟙 X) := IsQuasiProjective.of_isImmersion _
  exact ⟨K,d,h,K.isBlowup_π.isProjective (fg _) (𝟙 X), K.isBlowup_π.isIso_restrict O o,
    ⟨factorLift K.isBlowup_π hq d, factorLift_fac K.isBlowup_π hq d,
      fun g hg ↦ factorLift_unique K.isBlowup_π hq d g hg⟩, A.blowup_action K.isBlowup_π h⟩

#print axioms orbit_centre
#print axioms stable_multiple
#print axioms dominate
end
end Positive.Whole.IsolatedCentre
