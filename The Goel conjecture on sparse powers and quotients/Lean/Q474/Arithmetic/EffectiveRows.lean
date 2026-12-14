import Q474.Arithmetic.LocalRows

namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

abbrev RowData (R S : Type) := FactorRows R × S × S × S × S

def JointRows {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : S) (z : RowData R S) : Prop :=
  IsUnit z.2.1 ∧ IsUnit z.2.2.2.1 ∧
  (∀ i, Prime (f (rowEntry z.1 i).1)) ∧
  (∀ i j, i ≠ j → ¬ Associated (f (rowEntry z.1 i).1) (f (rowEntry z.1 j).1)) ∧
  (∀ i, 0 < (rowEntry z.1 i).2.1 + (rowEntry z.1 i).2.2) ∧
  x = z.2.1 * ∏ i, f (rowEntry z.1 i).1 ^ (rowEntry z.1 i).2.1 ∧
  y = z.2.2.2.1 * ∏ i, f (rowEntry z.1 i).1 ^ (rowEntry z.1 i).2.2

theorem jointRows_of_localRows {R S : Type} [CommRing R] [CommRing S]
    {f : R →+* S} {t : R} {l : List R} {x y : S} {z : RowData R S}
    (hf : Function.Injective f)
    (hden : ∀ w : S, ∃ (d : ℕ) (p : R), w * f t ^ d = f p)
    (hl : LocalFactorList f t (x * y) l)
    (hz : LocalRows f l x y z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) :
    JointRows f x y z := by
  obtain ⟨hu,hv,hm,hd,he,hg⟩ := hz
  have hp := fun i => hl.2 _ (hm i).1
  refine ⟨isUnit_iff_exists_inv.mpr ⟨_,hu⟩,isUnit_iff_exists_inv.mpr ⟨_,hv⟩,
    fun i => (hp i).2.2,?_,fun i => (hm i).2,he,hg⟩
  intro i j hij h
  exact hd i j hij ((clear_prime_dvd f t hf hden (hp i).1 (hp i).2.1).mp h.dvd)

set_option maxHeartbeats 2400000 in
theorem effective_jointRows :
    Can (ALL (ι K S : Type) [Field K] [CommRing S] [IsDomain S]
      [UniqueFactorizationMonoid S] [ERep ι] [ERep K] [ERep S],
      finData ι ⟶ₑ enumField K ⟶ₑ ringOps S ⟶ₑ decEqE S ⟶ₑ enumerate S ⟶ₑ
      INPUT (f : MvPolynomial ι K →+* S) (x y : S) (l : List (MvPolynomial ι K)),
      ALL (t : MvPolynomial ι K) (_ : Function.Injective f)
        (_ : ∀ w : S, ∃ (d : ℕ) (p : MvPolynomial ι K), w * f t ^ d = f p)
        (_ : x ≠ 0) (_ : y ≠ 0) (_ : LocalFactorList f t (x * y) l),
      FIND z : RowData (MvPolynomial ι K) S, JointRows f x y z) := by
  eff_intro' ι K S f x y l t hf hden hx hy hl
  eff_have : INPUT p q : MvPolynomial ι K, getE (p ∣ q)
  · eff_intro p q
    eff_apply effective_mv_dvd ι K p q <;> eff
  eff_obtain z hz : FIND z : RowData (MvPolynomial ι K) S,
      LocalRows f l x y z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  · eff_search
    · exact local_rows_exists hx hy hl
    · eff_change enumerate (List (AddMonoidAlgebra K (ι →₀ ℕ) × ℕ × ℕ) × S × S × S × S)
      eff
    · eff_intro z
      eff_apply can_semi_of_decide
      unfold LocalRows rowEntry
      eff
  eff_use z
  · eff
  exact jointRows_of_localRows hf hden hl hz

end
end Q474.Arithmetic

