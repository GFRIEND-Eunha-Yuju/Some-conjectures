import TestTorsion59Model
import TestWall58Annihilator
/-! The defect is supported at the specified point, not just at an
unspecified proper closed subset. No base change is made to choose the class. -/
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

section
variable {A : Type} [CommRing A] {Z : Scheme.{0}} (f : Z ⟶ Sp A)
    (I : Ideal A)

/-- This very class remains nonzero at the prime, not merely some element of
its ambient module. -/
def AtPoint (M : ModSh.{0,0,0} Z.𝒪) (j : ℤ) : Prop :=
  letI := M.scalar f.spSections
  ∃ a : M.H j, a ≠ 0 ∧ ∀ r : A, r • a = 0 → r ∈ I

lemma ann_le {B : Type} [AddCommGroup B] [Module A B]
    (maxi : I.IsMaximal) (a : B) (ha : a ≠ 0) (kill : ∀ s ∈ I, s • a = 0) :
    ∀ r : A, r • a = 0 → r ∈ I := by
  intro r hr
  by_contra hn
  obtain ⟨y,i,hi,h⟩ := maxi.exists_inv hn
  apply ha
  calc
    a = (y * r + i) • a := by rw [h, one_smul]
    _ = 0 := by rw [add_smul, mul_smul, hr, smul_zero, kill i hi, add_zero]

lemma pinpoint {M N Q : ModSh.{0,0,0} Z.𝒪} {u : M.Hom N} {v : N.Hom Q}
    (e : ShortExact u v) (maxi : I.IsMaximal)
    (kill : ∀ r ∈ I, Q.smulEnd (f.spSections r) = 0)
    (j : ℤ) (bad : ¬ Function.Bijective (u.H j)) : AtPoint f I M j ∨ AtPoint f I N j := by
  let := M.scalar f.spSections
  let := N.scalar f.spSections
  let := Q.scalar f.spSections
  have k (l : ℤ) (b : Q.H l) (r : A) (hr : r ∈ I) : r • b = 0 := by
    rw [← Q.smulEnd_H f.spSections, kill r hr, ModSh.Hom.zero_H]
    rfl
  rcases not_and_or.mp bad with hin|hsu
  · left
    unfold Function.Injective at hin
    push Not at hin
    obtain ⟨a,b,hab,ne⟩ := hin
    have hz : u.H j (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨c,hc⟩ := (e.les.left (sub_add_cancel j 1) _).mp hz
    refine ⟨a-b,sub_ne_zero.mpr ne,ann_le I maxi _ (sub_ne_zero.mpr ne) ?_⟩
    intro r hr
    rw [← hc, ← e.conn_smul f.spSections, k _ _ r hr, map_zero]
  · right
    unfold Function.Surjective at hsu
    push Not at hsu
    obtain ⟨a,ha⟩ := hsu
    have ne : v.H j a ≠ 0 := fun h ↦ by
      obtain ⟨b,hb⟩ := (e.les.mid j a).mp h
      exact ha b hb
    refine ⟨a,fun h ↦ ne (by rw [h, map_zero]),?_⟩
    intro r hr
    apply ann_le I maxi _ ne (k j _) r
    rw [← v.H_smul f.spSections, hr, map_zero]
end

theorem point_end (V : ComplexVariety) (hn : V.IsNormal) (D C : WeilDivisor V.scheme)
    (h : ∀ E, C E ≤ D E) {X : Scheme.{0}} (π : V.scheme ⟶ X) (b : X)
    (hd : ∀ E : PrimeDivisor V.scheme, D E = C E ∨ (D E = C E + 1 ∧ π E.1 = b))
    (s : Γ(X, ⊤)) (hs : s ∈ (X.toSpecΓ b).asIdeal) :
    (wall V hn D C h).smulEnd ((π ≫ X.toSpecΓ).spSections s) = 0 := by
  ext x : 2
  apply LinearMap.ext
  intro a
  change (π ≫ X.toSpecΓ).spCoord s x • a = 0
  rw [Scheme.Hom.comp_spCoord, Scheme.Hom.rawMap_apply, Scheme.Hom.spCoord_toSpecΓ,
    Scheme.Hom.mapOs_germOs]
  exact point_annihilates V hn D C h π b hd s hs x a

lemma point_max {X : Scheme.{0}} [IsAffine X] (x : X) (hx : IsClosed ({x} : Set X)) :
    (X.toSpecΓ x).asIdeal.IsMaximal := by
  apply (X.toSpecΓ x).isClosed_singleton_iff_isMaximal.mp
  rw [← Set.image_singleton]
  exact X.toSpecΓ.isClosedMap _ hx

#print axioms pinpoint
#print axioms point_end
#print axioms point_max
end Q478.Torsion59
