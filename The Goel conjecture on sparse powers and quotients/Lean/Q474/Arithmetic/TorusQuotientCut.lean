import Q474.Arithmetic.EffectiveTorusDivision
import Q474.Arithmetic.ExpansionCut

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField
noncomputable section

theorem JointRows.dvd_iff {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    {φ : R →+* S} {x y : S} {z : RowData R S} (h : JointRows φ x y z) :
    y ∣ x ↔ ∀ i, (rowEntry z.1 i).2.2 ≤ (rowEntry z.1 i).2.1 := by
  obtain ⟨ha,hu,hp,hd,_,hx,hy⟩ := h
  rw [hx,hy]
  apply hadamard_dvd_iff_le _ _ _ _ _ hu hp
  · exact fun i h => (hp i).not_dvd_one (h.trans ha.dvd)
  · exact fun i j h he => hd i j h.symm ((hp i).irreducible.associated_of_dvd
      (hp j).irreducible he)

def TorusQuotientCut {ι K : Type} [Fintype ι] [Field K] [NumberField K]
    (g : ι → K) (hg : ∀ i, g i ≠ 0) (x y : AddMonoidAlgebra K (Option ι → ℤ))
    (B : ℕ) : Prop :=
  ∀ r, x = y * r → TorusExpansionCut g hg r B

set_option maxHeartbeats 2400000 in
theorem effective_torus_quotient_cut (hexp : EffectiveTorusExpansion) :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : ι → K)
        (x y : AddMonoidAlgebra K (Option ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (hg : ∀ i, g i ≠ 0)
        (_ : ∀ c : ι → ℤ, c ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ c i) ^ m))
        (_ : y ≠ 0), FIND B : ℕ, TorusQuotientCut g hg x y B) := by
  unfold EffectiveTorusExpansion at hexp
  eff_intro' ι K a rel g x y hgen ha hr hg hind hy
  eff_cases hx : x = 0
  · eff
  · eff_use 0
    · eff
    intro r hr'
    have hz : r = 0 := (mul_eq_zero.mp (hr'.symm.trans hx)).resolve_left hy
    subst r
    intro m hm v hv u hu
    simp at hu
  eff_obtain q hq := effective_laurent_rows (Option ι) K a rel x y hgen ha hr hx hy
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_cases hd : y ∣ x
  · rw [hq.dvd_iff]
    unfold rowEntry
    eff
  · eff_obtain r hr' : FIND r : AddMonoidAlgebra K (Option ι → ℤ), x = y * r
    · eff_search
      · exact hd
      · eff
      · eff_intro r
        eff_apply can_semi_of_decide
        eff
    have hn : r ≠ 0 := fun h => hx (by rw [hr',h,mul_zero])
    eff_obtain B hB := hexp ι K a rel g r hgen ha hr hg hind hn
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_use B
    · eff
    intro t ht
    rwa [show t = r from mul_left_cancel₀ hy (ht.symm.trans hr')]
  · eff_use 0
    · eff
    exact fun r h => (hd ⟨r,h⟩).elim

end
end Q474.Arithmetic
