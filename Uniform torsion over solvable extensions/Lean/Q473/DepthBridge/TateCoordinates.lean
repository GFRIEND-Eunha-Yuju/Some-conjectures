import Q473.Limit.PadicReduction
import Q473.Rank.Lattice

/-! Finite-level coordinates of a free integral Tate module. -/

namespace Q473.DepthBridge

open Q473.Rank Q473.Limit

variable (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (a : ℕ)

/-- No nonzero integral vector is annihilated by a power of the prime. -/
theorem tateCoordinates_injective :
    Function.Injective (fun x : I → ℤ_[p] => (p ^ a) • x) := by
  intro x y he
  funext i
  have hi : (p ^ a) • x i = (p ^ a) • y i := congrFun he i
  rw [nsmul_eq_mul, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero a (Fact.out : p.Prime).ne_zero)) hi

private noncomputable def reduceCoordinates : (I → ℤ_[p]) →+ (I → ZMod (p ^ a)) where
  toFun x i := PadicInt.toZModPow a (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun i => map_add _ (x i) (y i)

private theorem reduceCoordinates_zero_iff (x : I → ℤ_[p]) :
    reduceCoordinates p I a x = 0 ↔ x ∈ multipleLattice ℤ_[p] (I → ℤ_[p]) (p ^ a) := by
  have hcoord (i : I) : PadicInt.toZModPow a (x i) = 0 ↔
      ∃ t : ℤ_[p], (p ^ a) • t = x i := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simp only [nsmul_eq_mul, Nat.cast_pow]
    exact ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩
  rw [mem_multipleLattice_iff]
  constructor
  · intro h
    choose t ht using fun i => (hcoord i).mp (congrFun h i)
    exact ⟨t, funext ht⟩
  · rintro ⟨t, ht⟩
    exact funext fun i => (hcoord i).mpr ⟨t i, congrFun ht i⟩

private noncomputable def tateCoordinateMap :
    ((I → ℤ_[p]) ⧸ multipleLattice ℤ_[p] (I → ℤ_[p]) (p ^ a)) →+ (I → ZMod (p ^ a)) :=
  QuotientAddGroup.lift (multipleLattice ℤ_[p] (I → ℤ_[p]) (p ^ a)).toAddSubgroup
    (reduceCoordinates p I a) (fun x hx => (reduceCoordinates_zero_iff p I a x).mpr hx)

private theorem tateCoordinateMap_bijective : Function.Bijective (tateCoordinateMap p I a) := by
  constructor
  · intro x y h
    have hz : tateCoordinateMap p I a (x - y) = 0 := by rw [map_sub, h, sub_self]
    apply sub_eq_zero.mp
    obtain ⟨v, hv⟩ := (multipleLattice ℤ_[p] (I → ℤ_[p]) (p ^ a)).mkQ_surjective (x - y)
    rw [← hv] at hz ⊢
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (reduceCoordinates_zero_iff p I a v).mp hz
  · intro z
    let : NeZero (p ^ a) := ⟨pow_ne_zero a (Fact.out : p.Prime).ne_zero⟩
    refine ⟨(multipleLattice ℤ_[p] (I → ℤ_[p]) (p ^ a)).mkQ
      (fun i => ((z i).val : ℤ_[p])), ?_⟩
    funext i
    change PadicInt.toZModPow a ((z i).val : ℤ_[p]) = z i
    rw [map_natCast, ZMod.natCast_zmod_val]

/-- Reduction in every coordinate identifies the quotient by p^a multiples. -/
noncomputable def tateCoordinates :
    ((I → ℤ_[p]) ⧸ multipleLattice ℤ_[p] (I → ℤ_[p]) (p ^ a)) ≃+ (I → ZMod (p ^ a)) :=
  AddEquiv.ofBijective (tateCoordinateMap p I a) (tateCoordinateMap_bijective p I a)

theorem tateCoordinates_mk (x : I → ℤ_[p]) :
    tateCoordinates p I a ((multipleLattice ℤ_[p] (I → ℤ_[p]) (p ^ a)).mkQ x) =
      padicReduction p I a (padicLatticeEquiv p I x) := rfl

theorem tateCoordinates_card :
    Nat.card ((I → ℤ_[p]) ⧸ multipleLattice ℤ_[p] (I → ℤ_[p]) (p ^ a)) =
      p ^ (a * Fintype.card I) := by
  classical
  let : NeZero (p ^ a) := ⟨pow_ne_zero a (Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (tateCoordinates p I a).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, pow_mul]

end Q473.DepthBridge
