import Q473.Main.Fixed
namespace Q473.Main
open Q473.Global
variable {G A : Type*} [Group G] [AddCommGroup A]
variable (ρ : G → (A ≃+ A))

theorem fixedTorsion_cardinality (H : Subgroup G) (g h : ℕ)
    (hH : Subgroup.derivedSeries G h ≤ H) (S : Finset ℕ) (e : ℕ → ℕ)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (support : ∀ p : ℕ, Nat.Prime p → ∀ x : A,
      x ≠ 0 → p • x = 0 → fixedAt ρ h x → p ∈ S)
    (primary : ∀ p ∈ S, ∀ k : ℕ, ∀ x : A, (p ^ k) • x = 0 →
      fixedAt ρ h x → (p ^ e p) • x = 0)
    (divisionCard : ∀ n : ℕ, 0 < n →
      Finite ↥(division A n) ∧ Nat.card ↥(division A n) ≤ n ^ (2 * g)) :
    Finite ↥(fixedTorsion ρ H) ∧
      Nat.card ↥(fixedTorsion ρ H) ≤ ∏ p ∈ S, p ^ (2 * g * e p) := by
  let T := fixedTorsion ρ H
  have fixed : ∀ x : T, fixedAt ρ h (x : A) :=
    fun x u hu => x.property.1 u (hH hu)
  refine torsion_card_bound (A := ↥T) g S e primes ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨n, hn, hx⟩ := x.property.2
    exact ⟨n, hn, Subtype.ext hx⟩
  · intro p hp x hx hz
    exact support p hp x.val (fun he => hx (Subtype.ext he))
      (congrArg T.subtype hz) (fixed x)
  · intro p hp k x hx
    exact Subtype.ext (primary p hp k x.val (congrArg T.subtype hx) (fixed x))
  · intro n hn
    obtain ⟨hf, hc⟩ := divisionCard n hn
    let f : {x : T // n • x = 0} → ↥(division A n) :=
      fun x => ⟨x.val.val, congrArg T.subtype x.property⟩
    have hi : Function.Injective f := by
      intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(division A n) => z.val) hxy))
    letI := hf
    exact ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans hc⟩

theorem division_card_of_equiv (g n : ℕ) (hn : 0 < n)
    (e : ↥(division A n) ≃ (Fin (2 * g) → ZMod n)) :
    Finite ↥(division A n) ∧ Nat.card ↥(division A n) ≤ n ^ (2 * g) := by
  letI : NeZero n := ⟨hn.ne'⟩
  refine ⟨Finite.of_injective e e.injective, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end Q473.Main

