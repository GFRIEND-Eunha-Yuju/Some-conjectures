import Mathlib
import Q475.DescentSupport
import Q475.DescentTransfer

namespace Q475

variable {A F J : Type*} [AddCommGroup A] [Field F] [Algebra ℂ F]

/-- Minimise the number of terms without changing their polynomial coefficients. -/
theorem minimal_character_relation (χ : A → F) (h0 : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v)
    (L : Submodule ℤ A) (T : F)
    (hT : IsAlgebraic (IntermediateField.adjoin ℂ (χ '' (L : Set A))) T) :
    ∃ (S : Finset A) (p : A → Polynomial ℂ),
      S.Nonempty ∧ (∀ v ∈ S, v ∈ L ∧ p v ≠ 0) ∧
      (∑ v ∈ S, Polynomial.aeval T (p v) * χ v) = 0 ∧
      ∀ R : Finset A, R ⊂ S → R.Nonempty →
        (∑ v ∈ R, Polynomial.aeval T (p v) * χ v) ≠ 0 := by
  classical
  obtain ⟨S, p, hS, hp, he⟩ :=
    exists_character_polynomial_relation χ h0 hadd L T hT
  let P : ℕ → Prop := fun n => ∃ R : Finset A, R.card = n ∧ R ⊆ S ∧
    R.Nonempty ∧ (∑ v ∈ R, Polynomial.aeval T (p v) * χ v) = 0
  have ex : ∃ n, P n := ⟨S.card, S, rfl, Finset.Subset.refl _, hS, he⟩
  obtain ⟨R, hcard, hsub, hne, hsum⟩ := Nat.find_spec ex
  refine ⟨R, p, hne, fun v hv => hp v (hsub hv), hsum, ?_⟩
  intro B hB hneB hsumB
  have hlt : B.card < Nat.find ex := hcard ▸ Finset.card_lt_card hB
  exact Nat.find_min ex hlt ⟨B, rfl, fun v hv => hsub (hB.1 hv), hneB, hsumB⟩

/-- A support confined to a single exponent cannot give a relation at a
transcendental coordinate. -/
theorem nonzero_difference_lattice (χ : A → F) (h0 : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v)
    (T : F) (hT : ¬ IsAlgebraic ℂ T)
    (S : Finset A) (p : A → Polynomial ℂ)
    (hS : S.Nonempty) (hp : ∀ v ∈ S, p v ≠ 0)
    (he : (∑ v ∈ S, Polynomial.aeval T (p v) * χ v) = 0)
    (L : Submodule ℤ A) (hd : ∀ v ∈ S, ∀ w ∈ S, v - w ∈ L) : L ≠ ⊥ := by
  classical
  intro hbot
  obtain ⟨v, hv⟩ := hS
  have hsingle : S = {v} := by
    ext w
    rw [Finset.mem_singleton]
    refine ⟨fun hw => sub_eq_zero.mp ?_, fun hw => hw.symm ▸ hv⟩
    have hmem := hd w hw v hv
    rwa [hbot, Submodule.mem_bot] at hmem
  rw [hsingle, Finset.sum_singleton] at he
  have hχ : χ v ≠ 0 := by
    intro h
    have hprod := hadd v (-v)
    rw [add_neg_cancel, h0, h, zero_mul] at hprod
    exact one_ne_zero hprod
  exact hT ⟨p v, hp v hv, (mul_eq_zero.mp he).resolve_right hχ⟩

/-- Descend inside one ambient lattice. At each stage only coordinates
transcendental over the constant field require a polynomial relation. -/
theorem descent_false (χ : A → F) (m : A → J → F) (h0 : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v)
    (hlin : ∀ (S : Finset A) (p : A → ℂ), (∃ u ∈ S, p u ≠ 0) →
      ∑ u ∈ S, algebraMap ℂ F (p u) * χ u ≠ 0)
    (hvar : ∃ u : A, u ≠ 0)
    (hfaith : ∀ u : A, (∀ j, IsAlgebraic ℂ (m u j)) → u = 0)
    (hslow : ∀ L : Submodule ℤ A, L ≠ ⊥ →
      ∃ L' : Submodule ℤ A, L' ≤ L ∧ Module.finrank ℤ L' < Module.finrank ℤ L ∧
        ∀ u ∈ L, ∀ j : J, ¬ IsAlgebraic ℂ (m u j) →
        ∀ (S : Finset A) (p : A → Polynomial ℂ), S.Nonempty →
          (∀ v ∈ S, v ∈ L ∧ p v ≠ 0) →
          (∑ v ∈ S, Polynomial.aeval (m u j) (p v) * χ v) = 0 →
          (∀ R : Finset A, R ⊂ S → R.Nonempty →
            (∑ v ∈ R, Polynomial.aeval (m u j) (p v) * χ v) ≠ 0) →
          ∀ v ∈ S, ∀ w ∈ S, v - w ∈ L')
    (halg : ∀ u j, IsAlgebraic (IntermediateField.adjoin ℂ (Set.range χ)) (m u j)) :
    False := by
  classical
  let P : ℕ → Prop := fun d => ∃ L : Submodule ℤ A, Module.finrank ℤ L = d ∧
    L ≠ ⊥ ∧ ∀ u ∈ L, ∀ j, ¬ IsAlgebraic ℂ (m u j) →
      IsAlgebraic (IntermediateField.adjoin ℂ (χ '' (L : Set A))) (m u j)
  have ex : ∃ d, P d := by
    refine ⟨_, ⊤, rfl, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hvar
      intro he
      have hm : u ∈ (⊤ : Submodule ℤ A) := Submodule.mem_top
      rw [he, Submodule.mem_bot] at hm
      exact hu hm
    · intro u _ j _
      have htop : χ '' ((⊤ : Submodule ℤ A) : Set A) = Set.range χ := by
        change χ '' Set.univ = Set.range χ
        exact Set.image_univ
      exact Eq.mpr (congrArg (fun s : Set F =>
        IsAlgebraic (IntermediateField.adjoin ℂ s) (m u j)) htop) (halg u j)
  obtain ⟨L, hrank, hne, hL⟩ := Nat.find_spec ex
  obtain ⟨L', hsub, hlt, hstep⟩ := hslow L hne
  apply Nat.find_min ex (hlt.trans_eq hrank)
  refine ⟨L', rfl, ?_, ?_⟩
  · obtain ⟨u, hu, hnu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hv : ¬ ∀ j, IsAlgebraic ℂ (m u j) := fun h => hnu (hfaith u h)
    obtain ⟨j, hj⟩ := not_forall.mp hv
    obtain ⟨S, p, hS, hp, he, hmin⟩ :=
      minimal_character_relation χ h0 hadd L (m u j) (hL u hu j hj)
    exact nonzero_difference_lattice χ h0 hadd (m u j) hj S p hS
      (fun v h => (hp v h).2) he L' (hstep u hu j hj S p hS hp he hmin)
  · intro u hu j hj
    obtain ⟨S, p, hS, hp, he, hmin⟩ :=
      minimal_character_relation χ h0 hadd L (m u j) (hL u (hsub hu) j hj)
    obtain ⟨v, hv⟩ := hS
    exact isAlgebraic_of_support_differences χ h0 hadd hlin (m u j) S p
      ⟨v, hv, (hp v hv).2⟩ he L' (hstep u (hsub hu) j hj S p ⟨v, hv⟩ hp he hmin)

end Q475
