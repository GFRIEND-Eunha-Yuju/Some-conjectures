import TestPower60Peel
import TestPower60Order

/-! # Detecting a given class on a single reduced prime, in the same degree

The intermediate divisor is allowed to be partway through a simultaneous
jump. The cohomology class on its restriction is the image of an actual lift,
not an unrelated class obtained by a nonvanishing dimension estimate. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Principal58
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

lemma drop_le {S : Scheme.{0}} (R : WeilDivisor S) (E F : PrimeDivisor S) :
    (R - Finsupp.single E (1 : ℤ) : WeilDivisor S) F ≤ R F := by
  classical
  by_cases h : E = F <;> simp [h]

variable (W : ComplexVariety) (hw : W.IsNormal) (A : RationalWeilDivisor W.scheme)
    (M : WeilDivisor W.scheme) (u : ℚ)

/-- At the marked prime the residual coefficient is exactly one. -/
def OnPrime (j : ℤ) (a : (divMod W hw (rounded A M u)).H j) : Prop :=
  ∃ (R : WeilDivisor W.scheme) (E : PrimeDivisor W.scheme) (v : ℚ),
    u < v ∧ 0 < M E ∧ window A M R v ∧ (R E : ℚ) = A E - v * (M E : ℚ) + 1 ∧
    (∀ F, M F = 0 → R F = rounded A M u F) ∧
    ∃ (l : ∀ F, R F ≤ rounded A M u F) (b : (divMod W hw R).H j),
      (inc W hw (rounded A M u) R l).H j b = a ∧
      (inc W hw R (R - Finsupp.single E 1) (drop_le R E)).range.mkQ.H j b ≠ 0

lemma single_layer (hm : ∀ F, 0 ≤ M F) (w : ℚ) (huw : u ≤ w)
    (j : ℤ) (a : (divMod W hw (rounded A M u)).H j)
    (ha : ∀ c, (inc W hw (rounded A M u) (rounded A M w) (round_le A M hm huw)).H j c ≠ a) :
    OnPrime W hw A M u j a := by
  let D := rounded A M u
  let P := fun R : WeilDivisor W.scheme ↦ ∃ (h : ∀ F, R F ≤ D F) (b : (divMod W hw R).H j),
    (inc W hw D R h).H j b = a
  have yes : P D := by
    refine ⟨fun _ ↦ le_rfl,a,?_⟩
    have e : inc W hw D D (fun _ ↦ le_rfl) = ModSh.Hom.id _ := by
      ext x : 2; exact LinearMap.ext fun _ ↦ rfl
    rw [e,ModSh.Hom.id_H]; rfl
  have no : ¬ P (rounded A M w) := fun ⟨_,c,hc⟩ ↦ ha c hc
  obtain ⟨R,E,v,uv,_,he,win,eq,l,lo,⟨_,b,hb⟩,bad⟩ := peel A M hm huw P yes no
  refine ⟨R,E,v,uv,he,win,eq,?_,l,b,hb,?_⟩
  · intro F hF
    have e : rounded A M u F = rounded A M w F := by simp [hF]
    exact le_antisymm (l F) (e ▸ (lo F).trans (drop_le R E F))
  · intro hzero
    let Q : WeilDivisor W.scheme := R - Finsupp.single E 1
    obtain ⟨c,hc⟩ := ((exact_wall W hw R Q (drop_le R E)).les.mid j b).mp hzero
    let hl := fun F ↦ (drop_le R E F).trans (l F)
    have e : inc W hw D Q hl = (inc W hw D R l).comp (inc W hw R Q (drop_le R E)) := by
      ext x : 2; exact LinearMap.ext fun _ ↦ rfl
    apply bad
    refine ⟨hl,c,?_⟩
    rw [e,ModSh.Hom.comp_H,AddMonoidHom.comp_apply,hc]
    exact hb

lemma shift (n : ℕ) (F : PrimeDivisor W.scheme) :
    rounded A M u F - rounded A M (u + n) F = (n : ℤ) * M F := by
  have he : A F - (u + n) * (M F : ℚ) = A F - u * (M F : ℚ) - ↑((n : ℤ) * M F) := by
    push_cast; ring
  rw [rounded_apply,rounded_apply,he,Int.ceil_sub_intCast]
  omega

#print axioms single_layer
#print axioms shift
end Q478.Power60
