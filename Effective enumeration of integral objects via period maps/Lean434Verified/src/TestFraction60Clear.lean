import TestFraction60Index

noncomputable section
namespace Q478.Fraction60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {S : Scheme.{0}}

/-- The fractional boundary is the round-up defect, not the fractional part
of the expression before negating. -/
def delta (A : RationalWeilDivisor S) (M : WeilDivisor S) (u : ℚ) : RationalWeilDivisor S :=
  rationalize S (rounded A M u) - (A - u • rationalize S M)

def semi (P : RationalWeilDivisor S) (M : WeilDivisor S) (u : ℚ) : RationalWeilDivisor S :=
  -P - u • rationalize S M

lemma delta_apply (A : RationalWeilDivisor S) (M : WeilDivisor S) (u : ℚ) (E : PrimeDivisor S) :
    delta A M u E = (⌈A E - u * (M E : ℚ)⌉ : ℤ) - (A E - u * (M E : ℚ)) := by
  change ((rounded A M u E : ℤ) : ℚ) - (A E - u * (M E : ℚ)) = _
  rw [rounded_apply]

theorem delta_range (A : RationalWeilDivisor S) (M : WeilDivisor S) (u : ℚ) (E : PrimeDivisor S) :
    0 ≤ delta A M u E ∧ delta A M u E < 1 := by
  rw [delta_apply]
  exact ⟨sub_nonneg.mpr (Int.le_ceil _),sub_lt_iff_lt_add'.mpr (Int.ceil_lt_add_one _)⟩

theorem delta_off {A : RationalWeilDivisor S} {M : WeilDivisor S} (u : ℚ)
    {E : PrimeDivisor S} (h : A E = 0 ∧ M E = 0) : delta A M u E = 0 := by
  simp [delta_apply,h.1,h.2]

theorem rational_eq (K M : WeilDivisor S) (P : RationalWeilDivisor S) (u : ℚ) :
    rationalize S (rounded (rationalize S K - P) M u) =
      rationalize S K + delta (rationalize S K - P) M u + semi P M u := by
  unfold delta semi
  abel

/-- One and the same integer `m` clears every divisor in the formula. `L`
is the moving summand itself (not its linear equivalence class). -/
structure Cleared (V : ComplexVariety) (K M D : WeilDivisor V.scheme)
    (P : RationalWeilDivisor V.scheme) (u : ℚ) (m : ℕ) (B L : WeilDivisor V.scheme) : Prop where
  pos : 0 < m
  wall : rounded (rationalize V.scheme K - P) M u = D
  mult : rationalize V.scheme L = (m : ℚ) • semi P M u
  free : FreeDiv V L
  integral : m • (D - K) = B + L

variable {V : ComplexVariety} {K M D B L : WeilDivisor V.scheme}
    {P : RationalWeilDivisor V.scheme} {m : ℕ} {u : ℚ}

namespace Cleared
variable (h : Cleared V K M D P u m B L)
include h

theorem rational : rationalize V.scheme D = rationalize V.scheme K +
    delta (rationalize V.scheme K - P) M u + semi P M u := h.wall ▸ rational_eq K M P u

theorem boundary : rationalize V.scheme B =
    (m : ℚ) • delta (rationalize V.scheme K - P) M u := by
  ext E
  have he := DFunLike.congr_fun h.integral E
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.sub_apply,Finsupp.add_apply] at he
  have e : (m : ℚ) * ((D E : ℚ) - K E) = (B E : ℚ) + L E := by exact_mod_cast he
  have eL : (L E : ℚ) = (m : ℚ) * semi P M u E := DFunLike.congr_fun h.mult E
  have eD : (D E : ℚ) = (K E : ℚ) + delta (rationalize V.scheme K - P) M u E + semi P M u E :=
    DFunLike.congr_fun h.rational E
  change (B E : ℚ) = (m : ℚ) * delta (rationalize V.scheme K - P) M u E
  rw [eL,eD] at e
  linear_combination -e

theorem bounds (E : PrimeDivisor V.scheme) : 0 ≤ B E ∧ B E < (m : ℤ) := by
  have hm : 0 < (m : ℚ) := by exact_mod_cast h.pos
  have he : (B E : ℚ) = (m : ℚ) * delta (rationalize V.scheme K - P) M u E :=
    DFunLike.congr_fun h.boundary E
  have hb := delta_range (rationalize V.scheme K - P) M u E
  have lo : 0 ≤ (B E : ℚ) := he.symm ▸ mul_nonneg hm.le hb.1
  have hi : (B E : ℚ) < m := he.symm ▸ (mul_lt_mul_of_pos_left hb.2 hm).trans_eq (mul_one _)
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

theorem off (E : PrimeDivisor V.scheme) (ho : (rationalize V.scheme K - P) E = 0 ∧ M E = 0) :
    delta (rationalize V.scheme K - P) M u E = 0 ∧ B E = 0 := by
  have he : (B E : ℚ) = (m : ℚ) * delta (rationalize V.scheme K - P) M u E :=
    DFunLike.congr_fun h.boundary E
  rw [delta_off u ho,mul_zero] at he
  exact ⟨delta_off u ho,by exact_mod_cast he⟩

theorem generated (hn : V.IsNormal) : (divMod V hn L).Generated ∧
    ∀ y : V.scheme, (divMod V hn L).FreeAt y Unit :=
  ⟨h.free.generated hn,line V hn L h.free.equations⟩

/-- A local choice of branch divisor in the global linear system. The extra
part is effective and misses the prescribed point. No Bertini or smoothness
claim for that extra divisor is built into this statement. -/
theorem branch (y : V.scheme) :
    ∃ (U : V.scheme.Opens) (_ : y ∈ U) (v : V.scheme.functionFieldˣ) (G : WeilDivisor V.scheme),
      (∀ E, 0 ≤ G E) ∧ (∀ E : PrimeDivisor V.scheme, E.1 ∈ U → G E = 0) ∧
      m • (D - K) + principalDivisor V.scheme v = B + G := by
  obtain ⟨U,hy,v,hv,ev⟩ := h.free y
  refine ⟨U,hy,v,principalDivisor V.scheme v + L,fun E ↦ ?_,fun E he ↦ ?_,?_⟩
  · rw [Finsupp.add_apply,principalDivisor_apply]; exact hv E
  · rw [Finsupp.add_apply,principalDivisor_apply]; exact ev E he
  · rw [h.integral]; abel

end Cleared

/-- Explicitly clear a nonnegative rational coefficient at any common multiple. -/
lemma nat_coeff (hu : 0 ≤ u) (hd : u.den ∣ m) : ∃ q : ℕ, (q : ℚ) = (m : ℚ) * u := by
  obtain ⟨r,rfl⟩ := hd
  refine ⟨r*u.num.toNat,?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, mul_comm (u.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hu)

/-- The full construction for one coefficient, keeping the original `hQ`. -/
theorem clear_at {X : ComplexVariety} [IsAffine X.scheme] (hX : X.IsNormal)
    (f : V.scheme ⟶ X.scheme) [IsDominant f] {Q : RationalWeilDivisor X.scheme}
    (hQ : IsQCartier X.scheme Q) (hn : V.IsNormal) (K : WeilDivisor V.scheme)
    (hf : FreeDiv V (-M)) (hu : 0 ≤ u) (hm : 0 < m) (hi : hQ.data.index ∣ m) (hd : u.den ∣ m) :
    let P := pullbackQCartier hX f Q hQ
    let D := rounded (rationalize V.scheme K - P) M u
    ∃ B L, Cleared V K M D P u m B L := by
  intro P D
  obtain ⟨q,hq⟩ := nat_coeff hu hd
  obtain ⟨r,hr⟩ := hi
  let L := r • (-indexedPull hX f hQ) + q • (-M)
  refine ⟨m • (D - K) - L,L,hm,rfl,?_,((free_index hX f hQ hn).nsmul r).add (hf.nsmul q),
    (sub_add_cancel _ _).symm⟩
  ext E
  change (L E : ℚ) = (m : ℚ) * (-P E - u * (M E : ℚ))
  simp only [L,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.neg_apply]
  push_cast
  rw [indexedPull_apply,hq,hr,Nat.cast_mul]
  dsimp only [P]
  ring

#print axioms rational_eq
#print axioms Cleared.boundary
#print axioms Cleared.bounds
#print axioms Cleared.generated
#print axioms Cleared.branch
#print axioms clear_at
end Q478.Fraction60
