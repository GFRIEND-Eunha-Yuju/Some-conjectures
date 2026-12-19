import TestPower60Reselect
import TestPower60Positive
import TestPower60Anti

/-! # Supply a single anti-ample effective divisor on the log refinement

Choose the divisor and the smallness bound before choosing a finite étale cover,
a first-wall endpoint or an obstruction class.  The auxiliary SNC family need
not be the family produced inside `First`. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58 Q478.Torsion59
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X : ComplexVariety} {Y : BirationalModel X} {x : X.scheme} {s n : ℕ}
    {S : Fin s → Y.variety.scheme.IdealSheafData} {E : WeilDivisor Y.variety.scheme}

structure Supply (Y : BirationalModel X) (x : X.scheme) {s : ℕ}
    (S : Fin s → Y.variety.scheme.IdealSheafData) (E : WeilDivisor Y.variety.scheme) (n : ℕ) : Prop where
  snc : Y.variety.structural.SNC S
  away : ∀ F : PrimeDivisor Y.variety.scheme, (∀ k, F.1 ∉ (S k).support) →
    Order.coheight (Y.morphism F.1) = 1 ∧ Y.morphism F.1 ≠ x
  exact_support : ∀ F : PrimeDivisor Y.variety.scheme, E F = 0 ↔ ∀ k, F.1 ∉ (S k).support
  nonnegative : ∀ F, 0 ≤ E F
  bound : ∀ F, E F < (n : ℤ)
  pos : 0 < n
  ample : AmpleMove Y.variety (-E)

theorem supply_of_basic {r : Γ(X.scheme, ⊤)} (hr : r ≠ 0)
    (ha : Scheme.AmpleUnit (Y.morphism ⁻¹ᵁ X.scheme.basicOpen r : Set Y.variety.scheme))
    (snc : Y.variety.structural.SNC S)
    (away : ∀ F : PrimeDivisor Y.variety.scheme, (∀ k, F.1 ∉ (S k).support) →
      Order.coheight (Y.morphism F.1) = 1 ∧ Y.morphism F.1 ≠ x)
    (cover : ∀ z, Y.morphism z ∈ X.scheme.basicOpen r ↔ ∀ k, z ∉ (S k).support) :
    ∃ E n, Supply Y x S E n := by
  obtain ⟨D,g,H,hd,supp,model,amp,_⟩ := anti_of_ampleUnit Y.normal ha (Y.morphism.appTop r)
    (pull_nonzero Y.morphism r hr) (by rw [← Scheme.preimage_basicOpen_top])
  obtain ⟨a,n,_,hn,gen,he,hs,hz⟩ := anti_multiple Y.normal model amp hd
  refine ⟨a • D,n,snc,away,fun F ↦ ?_,he,hs,hn,gen⟩
  rw [← hz F,← cover F.1]
  have iff : 0 < D F ↔ Y.morphism F.1 ∉ X.scheme.basicOpen r := supp F
  exact (show D F = 0 ↔ ¬ 0 < D F by have := hd F; omega).trans (iff.not.trans not_not)

variable {W : ComplexVariety} {hw : W.IsNormal}
    {p : W.scheme ⟶ Y.variety.scheme} [IsFinite p] [Etale p]

lemma Supply.up (a : Supply Y x S E n) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme)
    [IsFinite p] [Etale p] :
    AmpleMove W (-lift p E) ∧ (∀ F, 0 ≤ lift p E F) ∧ (∀ F, lift p E F < (n : ℤ)) ∧
    ∀ F : PrimeDivisor W.scheme, lift p E F = 0 ↔ ∀ k, F.1 ∉ ((S k).comap p).support := by
  have eq : -lift p E = lift p (-E) := by ext F; rfl
  refine ⟨eq.symm ▸ a.ample.cover Y.normal hw p,fun F ↦ a.nonnegative (down p F),
    fun F ↦ a.bound (down p F),fun F ↦ ?_⟩
  rw [lift_apply,a.exact_support]
  simp only [Scheme.IdealSheafData.support_comap]
  rfl

variable {hX : X.IsNormal} {hx : IsClosed ({x} : Set X.scheme)}
    {d : ℕ} {ω : RationalTopForms X d} {K : WeilDivisor X.scheme}
    {hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)}
    {KY M Bt Lt Bc Lc : WeilDivisor Y.variety.scheme} {t c : ℚ} {l : ℕ}
    {T : Fin l → Y.variety.scheme.IdealSheafData}

theorem Supply.support_shift (a : Supply Y x S E n)
    (first : First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc)
    (hw : W.IsNormal) (hs : W.structural = p ≫ Y.variety.structural) (k : ℕ) :
    letI := dominant p
    let P := pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ
    W.structural.SNC (fun j ↦ (S j).comap p) ∧
    ∀ F : PrimeDivisor W.scheme, (∀ j, F.1 ∉ ((S j).comap p).support) →
      (rationalize W.scheme (lift p KY) - shiftBy P (lift p E) k) F = 0 ∧ lift p M F = 0 := by
  have := dominant p
  intro P
  have off : ∀ F : PrimeDivisor Y.variety.scheme, (∀ j, F.1 ∉ (S j).support) →
      discrepancy hX K hQ Y KY F = 0 ∧ M F = 0 := by
    intro F hf
    obtain ⟨hp,hx'⟩ := a.away F hf
    exact ⟨discrepancy_at_prime hX Y hQ first.klt.1 first.form F hp,
      le_antisymm (le_of_not_gt (mt (first.point F).2.2.mp hx')) (first.point F).2.1⟩
  obtain ⟨snc,away⟩ := cover_support hX Y.morphism hQ (K := KY) (M := M) a.snc off Y.normal hw p hs
  refine ⟨snc,fun F hf ↦ ⟨?_,(away F hf).2⟩⟩
  have he := ((a.up hw p).2.2.2 F).mpr hf
  change (lift p KY F : ℚ) - (P F + (k : ℚ)⁻¹ * (lift p E F : ℚ)) = 0
  rw [he,Int.cast_zero,mul_zero,add_zero]
  exact (away F hf).1

#print axioms supply_of_basic
#print axioms Supply.up
#print axioms Supply.support_shift
end Q478.Power60
