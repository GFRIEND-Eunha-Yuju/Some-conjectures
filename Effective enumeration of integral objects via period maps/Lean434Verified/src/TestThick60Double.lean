import TestThick60DoubleSNC
import TestThick60DoubleComp

/-! # Simultaneous jumps: cut the second prime on the first

For the inclusion `i` of the reduced first prime, take the *scheme*
fibre product with the reduced second prime. Only distinctness is needed
for exactness. `snc_double_rest` supplies smoothness and the remaining SNC
family on this same fibre product when the labels are SNC. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Wall58 Q478.Principal58 Q478.Twist58
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable (W : ComplexVariety) [Smooth W.structural] (hw : W.IsNormal)
    (R : WeilDivisor W.scheme) (E F : PrimeDivisor W.scheme) (hne : E ≠ F)
    {T : Scheme.{0}} (i : T ⟶ W.scheme)

section OnStratum
local notation "L" => i.map𝒪.pullMod (divMod W hw R)
local notation "P" => i.map𝒪.pullMod (divMod W hw (R - Finsupp.single F 1))
local notation "G" => i.map𝒪.pullHom (inc W hw R (R - Finsupp.single F 1) (drop_le R F))
local notation "J" => pullback.fst i (subschemeι (centre (Subtype.val F)))

omit [Smooth W.structural] in
theorem double_ker : (J).ker = (centre F.1).comap i := by
  rw [ker_fst_of_isClosedImmersion,ker_subschemeι]

/-- The cokernel calculation holds on *any* stratum, even without Tor vanishing. -/
def double_quotientEquiv : (G).range.quotient.Equiv ((J).map𝒪.pushMod ((J).map𝒪.pullMod L)) :=
  (prime_stratum_map W hw R F i).quotientEquiv J (double_ker W F i)

theorem double_quotientEquiv_comp :
    (double_quotientEquiv W hw R F i).toHom.comp (G).range.mkQ = ((J).map𝒪.unitMod L).transpose :=
  (prime_stratum_map W hw R F i).quotientEquiv_comp J (double_ker W F i)

variable [IsClosedImmersion i] [AlgebraicGeometry.IsReduced T]
    (hi : Set.range i = closure ({E.1} : Set W.scheme))
include hne hi

/-- Stalkwise monomorphism after restricting to the reduced prime `E`. -/
theorem double_injective (t : T) : Injective ((G) t) :=
  (prime_stratum_map W hw R F i).injective (prime_intersection_cartier W F E hne i hi) t

theorem double_shortExact : ShortExact G ((J).map𝒪.unitMod L).transpose :=
  (prime_stratum_map W hw R F i).shortExact J (double_ker W F i)
    (prime_intersection_cartier W F E hne i hi)

theorem double_lift_iff (q : ℤ) (a : (L).H q) :
    ((J).map𝒪.unitMod L).H q a = 0 ↔ ∃ b : (P).H q, (G).H q b = a :=
  (prime_stratum_map W hw R F i).lift_iff J (double_ker W F i)
    (prime_intersection_cartier W F E hne i hi) q a

/-- Keep the given class: a nonzero lift in the same degree, or a nonzero
image of this very class on the intersection. -/
theorem double_dichotomy (q : ℤ) (a : (L).H q) (ha : a ≠ 0) :
    (∃ b : (P).H q, b ≠ 0 ∧ (G).H q b = a) ∨ ((J).map𝒪.unitMod L).H q a ≠ 0 :=
  (prime_stratum_map W hw R F i).dichotomy J (double_ker W F i)
    (prime_intersection_cartier W F E hne i hi) q a ha
end OnStratum

include hne in
/-- Input exactly as in the output of the one-prime restriction step.
In the second branch the displayed map is a *single* restriction from `W`. -/
theorem double_embed (q : ℤ) (c : (divMod W hw R).H q)
    (hc : ((embed R (R - Finsupp.single E 1)).map𝒪.unitMod (divMod W hw R)).H q c ≠ 0) :
    let e := embed R (R - Finsupp.single E 1)
    let j := pullback.fst e (centre F.1).subschemeι
    (∃ b : (e.map𝒪.pullMod (divMod W hw (R - Finsupp.single F 1))).H q, b ≠ 0 ∧
      (e.map𝒪.pullHom (inc W hw R (R - Finsupp.single F 1) (drop_le R F))).H q b =
        (e.map𝒪.unitMod (divMod W hw R)).H q c) ∨
      ((j ≫ e).map𝒪.unitMod (divMod W hw R)).H q c ≠ 0 := by
  let e := embed R (R - Finsupp.single E 1)
  let j := pullback.fst e (centre F.1).subschemeι
  exact (double_dichotomy W hw R E F hne e (prime_range R E) q _ hc).imp_right
    (unit_comp_nonzero_iff e j _ q c).mpr

#print axioms double_ker
#print axioms double_quotientEquiv
#print axioms double_quotientEquiv_comp
#print axioms double_injective
#print axioms double_shortExact
#print axioms double_lift_iff
#print axioms double_dichotomy
#print axioms double_embed
end Q478.Power60
