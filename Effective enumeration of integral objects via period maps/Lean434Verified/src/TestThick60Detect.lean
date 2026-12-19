import TestThick60Comparison
import TestPower60Detect

/-! # Detection on the actual closed thickenings of a specified point

One exponent works for all higher powers and for every choice of pullback square.
-/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {A : Type} [CommRing A] {Z : Scheme.{0}} (f : Z ⟶ Sp A)
    (I : Ideal A) (maxi : I.IsMaximal) (M : ModSh.{0,0,0} Z.𝒪)
    [IsNoetherianRing A] [IsNoetherian Z] [IsProjective f] (hm : M.FP)
include hm maxi

/-- The pullback of the prescribed class is nonzero on every sufficiently
thick neighbourhood, without requiring the original family to be flat. -/
theorem detect_thick (j : ℤ) (a : M.H j)
    (ha : letI := M.scalar f.spSections; ∀ r : A, r • a = 0 → r ∈ I) :
    ∃ n : ℕ, 0 < n ∧ ∀ m ≥ n, ∀ {Y : Scheme.{0}} {i : Y ⟶ Z} {g : Y ⟶ Sp (A ⧸ (I ^ m))},
      IsPullback i g f (Sp.map (Ideal.Quotient.mk (I ^ m))) → (i.map𝒪.unitMod M).H j a ≠ 0 := by
  obtain ⟨n,hn,keep⟩ := detect f I maxi M hm j a ha
  refine ⟨n,hn,?_⟩
  intro m h Y i g sq
  exact (thick_nonzero_iff f M (I ^ m) sq j a).mpr (keep m h)

/-- Canonical fibre product version, also recording finite presentation there. -/
theorem detect_pullback (j : ℤ) (a : M.H j)
    (ha : letI := M.scalar f.spSections; ∀ r : A, r • a = 0 → r ∈ I) :
    ∃ n : ℕ, 0 < n ∧ ∀ m ≥ n,
      let i := pullback.fst f (Sp.map (Ideal.Quotient.mk (I ^ m)))
      (i.map𝒪.pullMod M).FP ∧ (i.map𝒪.unitMod M).H j a ≠ 0 := by
  obtain ⟨n,hn,keep⟩ := detect_thick f I maxi M hm j a ha
  refine ⟨n,hn,?_⟩
  intro m h i
  exact ⟨(i.map𝒪.isBC_unitMod M).fp hm,
    keep m h (IsPullback.of_hasPullback f (Sp.map (Ideal.Quotient.mk (I ^ m))))⟩

#print axioms detect_thick
#print axioms detect_pullback
end Q478.Power60
