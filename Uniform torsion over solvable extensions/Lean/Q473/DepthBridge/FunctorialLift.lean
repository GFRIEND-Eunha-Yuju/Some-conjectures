import Q473.DepthBridge.ProductRealization
import Q473.PrimeBridge.Lift

/-! Reconstruct the action on a product of two Tate lattices from all finite levels. -/

namespace Q473.DepthBridge

open Q473.Rank Q473.PrimeBridge

variable {p : ℕ} [Fact p.Prime] {J Z : Type} [Fintype J] [AddCommGroup Z]

/-- Equality in the finite quotient is coordinatewise equality modulo the prime power. -/
theorem levelMap_eq_iff_residues (a : ℕ) (u v : J → ℤ_[p]) :
    levelMap p J a u = levelMap p J a v ↔
      ∀ i, PadicInt.toZModPow a (u i) = PadicInt.toZModPow a (v i) := by
  rw [← (tateCoordinates p J a).injective.eq_iff]
  exact funext_iff

/-- Reduction at all levels separates integral vectors. -/
theorem levelMap_jointly_injective {u v : J → ℤ_[p]}
    (h : ∀ a, levelMap p J a u = levelMap p J a v) : u = v := by
  funext i
  exact padic_ext_positive fun a _ => (levelMap_eq_iff_residues a u v).mp (h a) i

/-- Compatible representatives admit a common lift, including at level zero. -/
private theorem lift_level_representatives (u : ℕ → J → ℤ_[p])
    (h : ∀ m n : ℕ, m ≤ n → levelMap p J m (u n) = levelMap p J m (u m)) :
    ∃ w : J → ℤ_[p], ∀ a, levelMap p J a w = levelMap p J a (u a) := by
  have hlift (i : J) : ∃ x : ℤ_[p], ∀ a : ℕ, 0 < a →
      PadicInt.toZModPow a x = PadicInt.toZModPow a (u a i) := by
    apply ExistsUnique.exists
    refine existsUnique_padic_lift (p := p) (fun n _ => PadicInt.toZModPow n (u n i)) ?_
    intro m n _ hmn
    exact (PadicInt.cast_toZModPow m n hmn (u n i)).trans
      ((levelMap_eq_iff_residues m (u n) (u m)).mp (h m n hmn) i)
  choose w hw using hlift
  refine ⟨w, fun a => (levelMap_eq_iff_residues a w (u a)).mpr ?_⟩
  intro i
  by_cases ha : 0 < a
  · exact hw i a ha
  · haveI : Subsingleton (ZMod (p ^ a)) :=
      ZMod.subsingleton_iff.mpr (by rw [Nat.eq_zero_of_not_pos ha, pow_zero])
    exact Subsingleton.elim _ _

/-- Every additive endomorphism of the point group acts on each compatible pair
of integral vectors by a unique compatible pair of integral vectors. -/
theorem lift_product_point
    (P : ∀ a, (TateLevel p J a × TateLevel p J a) →+ Z)
    (hi : ∀ a, Function.Injective (P a))
    (hk : ∀ a x, (p ^ a) • P a x = 0)
    (ho : ∀ a (z : Z), (p ^ a) • z = 0 → ∃ x, P a x = z)
    (htrans : ∀ m n : ℕ, m ≤ n → ∀ u v : J → ℤ_[p],
      (p ^ (n - m)) • P n (levelMap p J n u, levelMap p J n v) =
        P m (levelMap p J m u, levelMap p J m v))
    (t : AddMonoid.End Z) (u v : J → ℤ_[p]) :
    ∃! w : (J → ℤ_[p]) × (J → ℤ_[p]), ∀ a,
      t (P a (levelMap p J a u, levelMap p J a v)) =
        P a (levelMap p J a w.1, levelMap p J a w.2) := by
  have hpoint (a : ℕ) : ∃ x y : J → ℤ_[p],
      t (P a (levelMap p J a u, levelMap p J a v)) =
        P a (levelMap p J a x, levelMap p J a y) := by
    obtain ⟨⟨r, s⟩, hrs⟩ := ho a (t (P a (levelMap p J a u, levelMap p J a v)))
      (by rw [← map_nsmul, hk, map_zero])
    obtain ⟨x, rfl⟩ := (multipleLattice ℤ_[p] (J → ℤ_[p]) (p ^ a)).mkQ_surjective r
    obtain ⟨y, rfl⟩ := (multipleLattice ℤ_[p] (J → ℤ_[p]) (p ^ a)).mkQ_surjective s
    exact ⟨x, y, hrs.symm⟩
  choose x y hxy using hpoint
  have hcompat (m n : ℕ) (hmn : m ≤ n) :
      (levelMap p J m (x n), levelMap p J m (y n)) =
        (levelMap p J m (x m), levelMap p J m (y m)) := by
    apply hi m
    rw [← htrans m n hmn (x n) (y n), ← hxy n, ← map_nsmul,
      htrans m n hmn u v, hxy m]
  obtain ⟨r, hr⟩ := lift_level_representatives x
    (fun m n hmn => congrArg Prod.fst (hcompat m n hmn))
  obtain ⟨s, hs⟩ := lift_level_representatives y
    (fun m n hmn => congrArg Prod.snd (hcompat m n hmn))
  have hpair (a : ℕ) : t (P a (levelMap p J a u, levelMap p J a v)) =
      P a (levelMap p J a r, levelMap p J a s) := by
    rw [hr, hs, hxy]
  refine ⟨(r, s), hpair, ?_⟩
  intro w hw
  have heq (a : ℕ) := hi a ((hw a).symm.trans (hpair a))
  exact Prod.ext (levelMap_jointly_injective fun a => congrArg Prod.fst (heq a))
    (levelMap_jointly_injective fun a => congrArg Prod.snd (heq a))

end Q473.DepthBridge
