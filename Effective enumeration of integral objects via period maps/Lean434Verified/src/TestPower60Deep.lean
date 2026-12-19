import TestPower60Labels
import TestThick60MultiPrime

/-! # Detecting the same class on projective intersections of the full boundary

The starting component must be vertical. We maximize over the whole boundary,
including the fractional components. The nonzero class is never replaced. -/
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
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {hw : W.IsNormal} {R : WeilDivisor W.scheme} {q : ℤ}
    {c : (divMod W hw R).H q} {S : Finset (PrimeDivisor W.scheme)}

abbrev centres {X : Scheme.{0}} (S : Finset (PrimeDivisor X)) :=
  fun F : {F // F ∈ S} ↦ centre F.val.1

lemma projective_on_prime (W : ComplexVariety) (R : WeilDivisor W.scheme)
    (F : PrimeDivisor W.scheme) (proj : IsProjective (embed R (R - Finsupp.single F 1) ≫ W.structural))
    {Z : Scheme.{0}} (i : Z ⟶ W.scheme) [IsClosedImmersion i] (h : centre F.1 ≤ i.ker) :
    IsProjective (i ≫ W.structural) := by
  let e := embed R (R - Finsupp.single F 1)
  have le : e.ker ≤ i.ker := (prime_embed_ker R F).le.trans h
  let g := IsClosedImmersion.lift e i le
  have fac : g ≫ e = i := IsClosedImmersion.lift_fac e i le
  have : IsClosedImmersion (g ≫ e) := by rw [fac]; infer_instance
  have := IsClosedImmersion.of_comp g e
  have := IsProjective.of_isClosedImmersion g
  have : IsProjective (e ≫ W.structural) := proj
  rw [← fac, Category.assoc]
  exact IsProjective.comp _ _

/-- All conditions concern the same scheme-theoretic stratum. A lift is
provided for each *separate* unused prime, not a simultaneous lift. -/
def Deep (W : ComplexVariety) (hw : W.IsNormal) (R : WeilDivisor W.scheme) (q : ℤ)
    (c : (divMod W hw R).H q) (S : Finset (PrimeDivisor W.scheme)) (F : ↥S) (s : Set ↥S) : Prop :=
  let i := multiInclusion (centres S) s
  let a := (i.map𝒪.unitMod (divMod W hw R)).H q c
  MaxRestriction (centres S) (divMod W hw R) q c {F} s ∧ F ∈ s ∧ a ≠ 0 ∧
    IsProjective (i ≫ W.structural) ∧ Smooth (i ≫ W.structural) ∧
    (i ≫ W.structural).SNC (fun G : ↥(sᶜ) ↦ (centres S G.val).comap i) ∧
    topologicalKrullDim (multiIdeal (centres S) s).subscheme + (Nat.card s : WithBot ℕ∞) =
      topologicalKrullDim W.scheme ∧
    ∀ G : ↥S, G ∉ s →
      let j := pullback.fst i (centres S G).subschemeι
      (j ≫ i).ker = multiIdeal (centres S) (insert G s) ∧
      (j.map𝒪.unitMod (i.map𝒪.pullMod (divMod W hw R))).H q a = 0 ∧
      ∃ b : (i.map𝒪.pullMod (divMod W hw (R - Finsupp.single G.val 1))).H q, b ≠ 0 ∧
        (i.map𝒪.pullHom (inc W hw R (R - Finsupp.single G.val 1) (drop_le R G.val))).H q b = a

theorem deep_of_prime (snc : W.structural.SNC (centres S)) (F : ↥S)
    (proj : IsProjective (embed R (R - Finsupp.single F.val 1) ≫ W.structural))
    (hc : ((embed R (R - Finsupp.single F.val 1)).map𝒪.unitMod (divMod W hw R)).H q c ≠ 0) :
    ∃ s, Deep W hw R q c S F s := by
  obtain ⟨s,h⟩ := max_from_prime snc F R F.val rfl q c hc
  let i := multiInclusion (centres S) s
  have hi : i.ker = multiIdeal (centres S) s := ker_subschemeι _
  have hf : F ∈ s := h.contains (Set.mem_singleton F)
  have le : centre F.val.1 ≤ i.ker := by rw [hi]; exact le_iSup (fun k : s ↦ centres S k.val) ⟨F,hf⟩
  have rest := snc.stratum s hi
  refine ⟨s,h,hf,h.detected,projective_on_prime W R F.val proj i le,rest.smooth,rest,
    snc_intersection_dim snc s i hi (nonempty_of_H_ne_zero h.detected),?_⟩
  intro G hg
  exact h.prime_step snc i hi G hg G.val rfl

#print axioms projective_on_prime
#print axioms Deep
#print axioms deep_of_prime
end Q478.Power60
