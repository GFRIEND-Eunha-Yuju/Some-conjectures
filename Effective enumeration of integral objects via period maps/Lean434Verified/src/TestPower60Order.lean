import TestPower60Detect
import TestPrincipal58Local
import TestTorsion59Loss

/-! # From the actual point ideal to a *specific* divisorial inclusion

Local generators may differ between charts, but one generator works for every
prime in a chart. This is the Cartier condition on the point ideal, not on
its radical. The argument also works on every integral finite étale cover. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Principal58 Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
variable {X : ComplexVariety} [IsAffine X.scheme]

lemma divide_local (W : ComplexVariety) (hw : W.IsNormal) (D C : WeilDivisor W.scheme)
    (h : ∀ F, C F ≤ D F) (U : W.scheme.Opens) (z : W.scheme) (hz : z ∈ U)
    (s : Γ(W.scheme, ⊤)) (hs : s ≠ 0)
    (he : ∀ F : PrimeDivisor W.scheme, F.1 ∈ U →
      W.scheme.ord (W.scheme.germToFunctionField ⊤ s) F.1 = D F - C F)
    (a : divMod W hw C z) : ∃ b : divMod W hw D z,
      W.scheme.germOs ⊤ z trivial s • b = inc W hw D C h z a := by
  let g := W.scheme.germToFunctionField ⊤ s
  have hg : g ≠ 0 := (map_ne_zero_iff _ (W.scheme.germToFunctionField_injective _)).mpr hs
  let v : W.scheme.functionField := a.val
  have hb : v / g ∈ divSub W hw D z := by
    rw [mem_stalk_iff]
    filter_upwards [(mem_stalk_iff W hw C z v).mp a.property, U.isOpen.mem_nhds hz] with y ha hy
    by_cases h0 : v = 0
    · exact Or.inl (by rw [h0,zero_div])
    right
    intro F hf
    have := ha.resolve_left h0 F hf
    rw [ord_div _ _ _ h0 hg,show W.scheme.ord g F.1 = _ from he F (hf.symm ▸ hy)]
    omega
  refine ⟨⟨_,hb⟩, Subtype.ext ?_⟩
  change (W.scheme.presheaf.germ ⊤ z trivial s) • (v / g) = v
  rw [Algebra.smul_def,W.scheme.algebraMap_germ_eq_germToFunctionField
    (show z ∈ (⊤ : W.scheme.Opens) from trivial) s]
  exact mul_div_cancel₀ _ hg

variable (Y : BirationalModel X) (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))
    (log : LogPoint Y x hx) (M : WeilDivisor Y.variety.scheme)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E))
    (W : ComplexVariety) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
include log hm

theorem range_le_power (D C : WeilDivisor W.scheme) (h : ∀ F, C F ≤ D F)
    (n : ℕ) (step : ∀ F, D F - C F = (n : ℤ) * M (down p F)) :
    (inc W hw D C h).range ≤ multiples ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ)
      (divMod W hw D) ((X.scheme.toSpecΓ x).asIdeal ^ n) := by
  have := dominant p
  let π := p ≫ Y.morphism
  let f := π ≫ X.scheme.toSpecΓ
  let N := divMod W hw D
  let I := (X.scheme.toSpecΓ x).asIdeal
  rintro z _ ⟨a,rfl⟩
  obtain ⟨s,U,hs,hx',hz,_,eq⟩ := local_equation Y x hx log.1 hm (p z)
  have hmem : s ^ n ∈ I ^ n := Ideal.pow_mem_pow ((toSpec_mem _ _).mpr hx') n
  have hb : (N.smulEnd (f.spSections (s ^ n))).range ≤ multiples f N (I ^ n) :=
    le_iSup (fun t : ↥(I ^ n) ↦ (N.smulEnd (f.spSections t.val)).range) ⟨s ^ n,hmem⟩
  have ho (F : PrimeDivisor W.scheme) (hf : F.1 ∈ p ⁻¹ᵁ U.1) :
      W.scheme.ord (W.scheme.germToFunctionField ⊤ (π.appTop (s ^ n))) F.1 = D F - C F := by
    have hn := (map_ne_zero_iff _ (W.scheme.germToFunctionField_injective _)).mpr
      (pull_nonzero π s hs)
    have he := functionFieldPullback_germ p ⊤ (Y.morphism.appTop s)
    change _ = W.scheme.germToFunctionField ⊤ (π.appTop s) at he
    rw [map_pow,map_pow,← zpow_natCast,ord_zpow _ _ hn,← he,ord_etale Y.normal hw p F _
      ((map_ne_zero_iff _ (Y.variety.scheme.germToFunctionField_injective _)).mpr
        (pull_nonzero Y.morphism s hs)),step]
    exact congrArg ((n : ℤ) * ·) (eq (down p F) hf)
  obtain ⟨b,hb'⟩ := divide_local W hw D C h (p ⁻¹ᵁ U.1) z hz _
    (pull_nonzero π _ (pow_ne_zero n hs)) ho a
  apply hb z
  refine ⟨b,?_⟩
  change (π ≫ X.scheme.toSpecΓ).spCoord (s ^ n) z • b = _
  rw [Scheme.Hom.comp_spCoord, Scheme.Hom.rawMap_apply, Scheme.Hom.spCoord_toSpecΓ,
    Scheme.Hom.mapOs_germOs]
  exact hb'

#print axioms divide_local
#print axioms range_le_power
end Q478.Power60
