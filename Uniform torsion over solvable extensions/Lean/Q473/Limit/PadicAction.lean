import Q473.Limit.PadicReduction

/-! Finite permutation actions obtained by reducing a continuous faithful
linear action on the standard p-adic lattice. -/

namespace Q473.Limit

/-- Closed kernels suffice for the closed-fiber hypothesis in diagonal extraction. -/
theorem isClosed_fiber_of_isClosed_ker {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] (ρ : G →* H)
    (hker : IsClosed (ρ.ker : Set G)) (y : H) : IsClosed {x | ρ x = y} := by
  by_cases h : ∃ x, ρ x = y
  · obtain ⟨a, rfl⟩ := h
    have heq : {x | ρ x = ρ a} = (fun x => x * a⁻¹) ⁻¹' (ρ.ker : Set G) := by
      ext x
      change ρ x = ρ a ↔ ρ (x * a⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one]
    rw [heq]
    exact hker.preimage (continuous_id.mul continuous_const)
  · have heq : {x | ρ x = y} = ∅ := by
      ext x
      exact ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => False.elim hx⟩
    rw [heq]
    exact isClosed_empty

private theorem exists_permutation_action {G X Y : Type*} [Group G] [MulAction G X]
    (π : X → Y) (hsurj : Function.Surjective π)
    (hstable : ∀ (g : G) (x y : X), π x = π y → π (g • x) = π (g • y)) :
    ∃ ρ : G →* Equiv.Perm Y, ∀ g x, π (g • x) = ρ g • π x := by
  choose s hs using hsurj
  have hsurj : Function.Surjective π := fun z => ⟨s z, hs z⟩
  let act (g : G) (z : Y) := π (g • s z)
  have ha (g : G) (x : X) : act g (π x) = π (g • x) :=
    hstable g _ _ (hs (π x))
  have hinv (g : G) (z : Y) : act g⁻¹ (act g z) = z := by
    change act g⁻¹ (π (g • s z)) = z
    rw [ha, inv_smul_smul, hs]
  let perm (g : G) : Equiv.Perm Y :=
    { toFun := act g
      invFun := act g⁻¹
      left_inv := hinv g
      right_inv := fun z => by simpa only [inv_inv] using hinv g⁻¹ z }
  have h1 : perm 1 = 1 := by
    apply Equiv.ext
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    change act 1 (π x) = π x
    rw [ha, one_smul]
  have hmul (g h : G) : perm (g * h) = perm g * perm h := by
    apply Equiv.ext
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    change act (g * h) (π x) = act g (act h (π x))
    rw [ha, ha h, ha, mul_smul]
  exact ⟨{ toFun := perm, map_one' := h1, map_mul' := hmul }, fun g x => (ha g x).symm⟩

variable (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι]

theorem padicReduction_surjective (k : ℕ) : Function.Surjective (padicReduction p ι k) := by
  intro z
  letI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨padicLatticeEquiv p ι (fun i => ((z i).val : ℤ_[p])), ?_⟩
  funext i
  unfold padicReduction
  rw [Equiv.symm_apply_apply, map_natCast, ZMod.natCast_zmod_val]

theorem padicReduction_compatible {a k : ℕ} (h : a ≤ k)
    (x y : ↥(padicLattice p ι)) (heq : padicReduction p ι k x = padicReduction p ι k y) :
    padicReduction p ι a x = padicReduction p ι a y := by
  funext i
  unfold padicReduction
  rw [← PadicInt.cast_toZModPow a k h ((padicLatticeEquiv p ι).symm x i),
      ← PadicInt.cast_toZModPow a k h ((padicLatticeEquiv p ι).symm y i)]
  exact congrArg (fun t : ZMod (p ^ k) => (t.cast : ZMod (p ^ a))) (congrFun heq i)

/-- Equivariance, closed descending kernels, and separation follow from the
action on the lattice. The finite groups are permutation groups of the
finite residue modules. -/
theorem exists_padicReduction_action {G : Type*} [Group G] [TopologicalSpace G]
    [MulAction G ↥(padicLattice p ι)] [ContinuousSMul G ↥(padicLattice p ι)]
    [FaithfulSMul G ↥(padicLattice p ι)]
    (hlinear : ∀ g : G, ∃ f : (ι → ℚ_[p]) →ₗ[ℚ_[p]] (ι → ℚ_[p]),
      ∀ x : ↥(padicLattice p ι), (g • x : ↥(padicLattice p ι)).val = f x.val) :
    ∃ ρ : ∀ k : ℕ, G →* Equiv.Perm (ι → ZMod (p ^ k)),
      (Antitone fun k => (ρ k).ker) ∧
      (∀ k, IsClosed ((ρ k).ker : Set G)) ∧
      (∀ g : G, (∀ k, ρ k g = 1) → g = 1) ∧
      (∀ k g x, padicReduction p ι k (g • x) = ρ k g • padicReduction p ι k x) := by
  have hres (k : ℕ) (g : G) (x y : ↥(padicLattice p ι))
      (heq : padicReduction p ι k x = padicReduction p ι k y) :
      padicReduction p ι k (g • x) = padicReduction p ι k (g • y) := by
    obtain ⟨f, hf⟩ := hlinear g
    obtain ⟨t, ht, h⟩ := (padicReduction_eq_iff p ι k x y).mp heq
    let z : ↥(padicLattice p ι) := ⟨t, ht⟩
    refine (padicReduction_eq_iff p ι k _ _).mpr
      ⟨(g • z : ↥(padicLattice p ι)).val, (g • z : ↥(padicLattice p ι)).property, ?_⟩
    rw [hf, hf, hf, h, map_add, map_smul]
  choose ρ heqv using fun k => exists_permutation_action (padicReduction p ι k)
    (padicReduction_surjective p ι k) (hres k)
  have hmem (k : ℕ) (g : G) : g ∈ (ρ k).ker ↔
      ∀ x, padicReduction p ι k (g • x) = padicReduction p ι k x := by
    constructor
    · intro hg x
      change ρ k g = 1 at hg
      rw [heqv, hg, one_smul]
    · intro hg
      change ρ k g = 1
      apply Equiv.ext
      intro z
      obtain ⟨x, rfl⟩ := padicReduction_surjective p ι k z
      exact (heqv k g x).symm.trans (hg x)
  refine ⟨ρ, ?_, ?_, ?_, heqv⟩
  · intro a k hak g hg
    exact (hmem a g).mpr fun x =>
      padicReduction_compatible p ι hak _ _ ((hmem k g).mp hg x)
  · intro k
    have heq : ((ρ k).ker : Set G) =
        ⋂ x : ↥(padicLattice p ι), {g : G |
          padicReduction p ι k (g • x) = padicReduction p ι k x} := by
      ext g
      rw [Set.mem_iInter]
      exact hmem k g
    rw [heq]
    refine isClosed_iInter fun x => ?_
    have hc : Continuous (fun g : G => g • x) := continuous_id.smul continuous_const
    exact (isClosed_padicReduction_fiber p ι k (padicReduction p ι k x)).preimage hc
  · intro g hg
    refine FaithfulSMul.eq_of_smul_eq_smul (fun x : ↥(padicLattice p ι) => ?_)
    rw [one_smul]
    exact padicReduction_ext p ι _ _ fun k => (hmem k g).mp (hg k) x

end Q473.Limit
