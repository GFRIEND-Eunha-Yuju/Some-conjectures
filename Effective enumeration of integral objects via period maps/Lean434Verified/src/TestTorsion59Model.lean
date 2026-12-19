import TestTorsion59Lift
import TestRegular59Div

/-! A single, nonzero base function detects every higher cohomology group
of the given divisorial sheaf on the given finite étale cover. No regularity
or annihilation hypothesis on the detecting function is supplied by the caller. -/
noncomputable section
namespace Q478.Torsion59
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
  [IsProjective Y.morphism] [Smooth Y.variety.structural]
  (W : ComplexVariety) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme)
    [IsFinite p] [Etale p] (hstruct : W.structural = p ≫ Y.variety.structural)
include hstruct

theorem detect_div (D : WeilDivisor W.scheme) :
    ∃ r : Γ(X.scheme, ⊤), r ≠ 0 ∧
      let M := divMod W hw D
      let u := M.smulEnd (((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ).spSections r)
      ∃ reg : ∀ x, Function.Injective (u x), ∀ i : ℕ,
        let δ := (exact_quotient u reg).conn (i := (i : ℤ)) rfl
        Function.Exact ((reduce u).H i) δ ∧ Function.Surjective δ ∧
        (Function.Surjective ((reduce u).H i) ↔ Subsingleton (M.H ((i : ℤ) + 1))) := by
  let M := divMod W hw D
  let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
  let := M.scalar f.spSections
  obtain ⟨r,hr,k⟩ := uniform_div Y W hw p hstruct D
  let u := M.smulEnd (f.spSections r)
  have reg := Q478.Regular59.regular_div Y W hw p D r hr
  refine ⟨r,hr,reg,?_⟩
  intro i
  have kill : ∀ a, u.H ((i : ℤ)+1) a = 0 := by
    intro a
    rw [show u = M.smulEnd (f.spSections r) from rfl, M.smulEnd_H]
    exact k (i+1) (Nat.succ_pos _) a
  obtain ⟨e,s⟩ := reduction_exact u reg i kill
  exact ⟨e,s,reduction_iff u reg i kill⟩

theorem nonlift_div (D : WeilDivisor W.scheme) (hc : PositiveClass hw D) :
    ∃ r : Γ(X.scheme, ⊤), r ≠ 0 ∧
      let u := (divMod W hw D).smulEnd (((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ).spSections r)
      ∃ (i : ℕ) (b : u.range.quotient.H i), ∀ c, (reduce u).H i c ≠ b := by
  obtain ⟨r,hr,_,detect⟩ := detect_div Y W hw p hstruct D
  obtain ⟨_|i,hj,a,ha⟩ := hc
  · exact False.elim (lt_irrefl 0 hj)
  refine ⟨r,hr,i,?_⟩
  have ns := mt (detect i).2.2.mp (fun ss ↦ ha (ss.elim a 0))
  unfold Function.Surjective at ns
  push Not at ns
  exact ns

#print axioms detect_div
#print axioms nonlift_div
end Q478.Torsion59
