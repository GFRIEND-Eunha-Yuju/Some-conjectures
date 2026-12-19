import TestPower60Refine
import TestPower60Deep

/-! # The full labelled boundary on one fixed cover, for the same tight lift -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58 Q478.Torsion59
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {hw : W.IsNormal} {P : RationalWeilDivisor W.scheme}
    {K Q M J B L : WeilDivisor W.scheme} {u v : ℚ} {j : ℤ} {m n : ℕ}
    {b : (divMod W hw Q).H j} {T : Fin n → W.scheme.IdealSheafData}

/-- `B` is the actual fractional part, not the whole jumping divisor.
The maximum runs over `J ∪ B` and is taken separately through every prime of `J`. -/
def Packet (W : ComplexVariety) (hw : W.IsNormal) (K M Q : WeilDivisor W.scheme)
    (P : RationalWeilDivisor W.scheme) (v : ℚ) (m : ℕ) (J B L : WeilDivisor W.scheme)
    (j : ℤ) (b : (divMod W hw Q).H j) : Prop :=
  let S := J.support ∪ B.support
  Separate W K M Q P v m J B L ∧ J.support.Nonempty ∧ Disjoint J.support B.support ∧
    W.structural.SNC (centres S) ∧ W.structural.SNC (centres J.support) ∧
    (∃ f g k R A I, Root W (Q-J) K B L m f g k R A I) ∧
    ∀ (F : PrimeDivisor W.scheme) (hF : F ∈ J.support),
      ∃ s, Deep W hw Q j b S ⟨F,Finset.mem_union_left _ hF⟩ s

theorem Separate.packet (sep : Separate W K M Q P v m J B L) (snc : W.structural.SNC T)
    (off : ∀ F : PrimeDivisor W.scheme, (∀ k, F.1 ∉ (T k).support) →
      (rationalize W.scheme K - P) F = 0 ∧ M F = 0)
    (proj : ∀ F, 0 < M F → IsProjective (embed Q (Q - Finsupp.single F 1) ≫ W.structural))
    {a : (divMod W hw (rounded (rationalize W.scheme K - P) M u)).H j}
    (h : Tight W hw (rationalize W.scheme K - P) M u v j a Q b) :
    Packet W hw K M Q P v m J B L j b := by
  have := snc.smooth
  obtain ⟨allS,redS,disj⟩ := sep.labels snc off
  refine ⟨sep,by rw [sep.part]; exact h.active,disj,allS,redS,sep.clear.root hw,?_⟩
  intro F hF
  have hz := sep.vertical F (Finsupp.mem_support_iff.mp hF)
  have he := h.detect F (by rw [← sep.part]; exact hF)
  exact deep_of_prime (W := W) (S := J.support ∪ B.support) allS
    ⟨F,Finset.mem_union_left _ hF⟩ (proj F hz) he

variable {X : ComplexVariety} [IsAffine X.scheme] {hX : X.IsNormal}
    {Y : BirationalModel X} [IsProjective Y.morphism] {x : X.scheme} {hx : IsClosed ({x} : Set X.scheme)}
    {d : ℕ} {ω : RationalTopForms X d} {KX : WeilDivisor X.scheme}
    {hQ : IsQCartier X.scheme (rationalize X.scheme KX + 0)}
    {KY N Bt Lt Bc Lc : WeilDivisor Y.variety.scheme} {t c : ℚ}
    {U : Fin n → Y.variety.scheme.IdealSheafData}

theorem packet_cover (first : First hX Y x hx d ω KX hQ KY N t c U Bt Lt Bc Lc)
    (log : LogPoint Y x hx) (hu : u = t ∨ u = c) (huv : u < v)
    (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (hs : W.structural = p ≫ Y.variety.structural) (hw : W.IsNormal)
    (Q : WeilDivisor W.scheme) (j : ℤ) (b : (divMod W hw Q).H j) :
    letI := dominant p
    let V := pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme KX + 0) hQ
    let A := rationalize W.scheme (lift p KY) - V
    ∀ a, Tight W hw A (lift p N) u v j a Q b →
    ∃ B L, Packet W hw (lift p KY) (lift p N) Q V v (hQ.data.index * v.den)
      (ties A (lift p N) Q v) (lift p B) (lift p L) j b := by
  have := dominant p
  intro V A a h
  have hv : 0 ≤ v := (lt_of_lt_of_le first.ht
    ((hu.elim (fun h ↦ h.ge) (fun h ↦ first.pair.lt.le.trans_eq h.symm)) : t ≤ u)).le.trans huv.le
  obtain ⟨B',L',sep⟩ := separate_cover hX Y x hx log KX hQ KY N (fun E ↦ (first.point E).1)
    (fun E ↦ (first.point E).2.1) hw p hv u Q h.win h.same
  obtain ⟨s,off'⟩ := cover_support hX Y.morphism hQ (K := KY) (M := N)
    first.snc first.off Y.normal hw p hs
  refine ⟨B',L',sep.packet s off' ?_ h⟩
  intro F hF
  exact projective_prime Y x hx W p hs Q F ((first.point (down p F)).2.2.mp hF)

#print axioms Packet
#print axioms Separate.packet
#print axioms packet_cover
end Q478.Power60
