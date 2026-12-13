import Base404

namespace Guy

/-- Cut a transitive successor permutation at its specified closing edge. -/
theorem row_of_transitive {N : ℕ} [NeZero N] (π : Equiv.Perm (Fin N))
    (ht : ∀ x y, π.SameCycle x y)
    (hl : ∀ i, i.val + 1 = N → (π i).val = 0)
    (hp : ∀ i, i.val + 1 ≠ N → Nat.Prime (i.val + (π i).val + 2)) :
    ∃ σ : Equiv.Perm (Fin N), Row σ ∧ ∀ i j, i.val + 1 = j.val → π (σ i) = σ j := by
  classical
  have hcy : π.IsCycleOn (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)) := by
    rw [Finset.coe_univ]
    exact ⟨Set.bijOn_univ.mpr π.bijective, fun {x} _ {y} _ => ht x y⟩
  have hi : Function.Injective (fun i : Fin N => (π ^ i.val) 0) := by
    intro i j h
    apply Fin.ext
    exact hcy.injOn_pow_apply (Finset.mem_univ (0 : Fin N))
      (show i.val < _ by simpa using i.isLt) (show j.val < _ by simpa using j.isLt) h
  let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  have hs (i j : Fin N) (h : i.val + 1 = j.val) : π (σ i) = σ j := by
    change π ((π ^ i.val) 0) = (π ^ j.val) 0
    rw [← h, pow_succ', Equiv.Perm.mul_apply]
  have hz (i : Fin N) (h : i.val = 0) : (σ i).val = 0 := by
    change ((π ^ i.val) 0).val = 0
    simp [h]
  refine ⟨σ, ⟨hz, ?_, ?_⟩, hs⟩
  · intro i h
    have e : σ i = i := by
      apply π.injective
      have e' : π i = 0 := Fin.ext (hl i h)
      rw [e']
      change π ((π ^ i.val) 0) = 0
      rw [← Equiv.Perm.mul_apply, ← pow_succ', h]
      simpa using hcy.pow_card_apply (Finset.mem_univ (0 : Fin N))
    rwa [e]
  · intro i j hij
    rw [← hs i j hij]
    apply hp
    intro h
    have e : σ j = σ 0 := by
      rw [← hs i j hij]
      exact Fin.ext ((hl _ h).trans (hz 0 rfl).symm)
    have ej := σ.injective e
    simp [ej] at hij

end Guy
