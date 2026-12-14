import Q473.PrimeBridge.FiniteAction

namespace Q473.PrimeBridge

open Q473.DepthBridge

variable {Γ X N : Type*} [Group Γ] [AddCommGroup X] [DistribMulAction Γ X]
  [Fintype N] [DecidableEq N] {p : ℕ}

/-- A coordinate system compatible with multiplication by powers of p gives
entrywise compatible action matrices at all positive levels. -/
theorem finiteMatrix_castHom
    (e : ∀ n : ℕ, 0 < n → killedBy X p n ≃+ (N → ZMod (p ^ n)))
    (hcompat : ∀ {m n : ℕ} (hmn : m ≤ n) (hm : 0 < m) (hn : 0 < n)
      (x : killedBy X p n) (y : killedBy X p m),
      (p ^ (n - m)) • (x : X) = (y : X) → ∀ a,
        ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (e n hn x a) = e m hm y a)
    {m n : ℕ} (hmn : m ≤ n) (hm : 0 < m) (hn : 0 < n) (γ : Γ) (i j : N) :
    ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (finiteMatrix (e n hn) γ i j) =
      finiteMatrix (e m hm) γ i j := by
  let x : killedBy X p n := (e n hn).symm (Pi.single j 1)
  have hx : e n hn x = Pi.single j 1 := (e n hn).apply_symm_apply _
  let y : killedBy X p m := ⟨(p ^ (n - m)) • (x : X), by
    change (p ^ m) • ((p ^ (n - m)) • (x : X)) = 0
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hmn]
    exact x.property⟩
  have hy : e m hm y = Pi.single j 1 := by
    funext a
    rw [← hcompat hmn hm hn x y rfl a, hx]
    by_cases h : a = j
    · subst a
      simp only [Pi.single_eq_same, map_one]
    · simp [h]
  let act (k : ℕ) (t : killedBy X p k) : killedBy X p k := ⟨γ • (t : X), by
    change (p ^ k) • (γ • (t : X)) = 0
    have ht : (p ^ k) • (t : X) = 0 := t.property
    rw [smul_comm (p ^ k) γ, ht, smul_zero]⟩
  have hcolumn (k : ℕ) (hk : 0 < k) (t : killedBy X p k)
      (ht : e k hk t = Pi.single j 1) :
      finiteMatrix (e k hk) γ i j = e k hk (act k t) i := by
    have h := finiteMatrix_apply (e k hk) γ t (act k t) rfl
    rw [ht, Matrix.mulVec_single_one] at h
    exact congrFun h i
  rw [hcolumn n hn x hx, hcolumn m hm y hy]
  exact hcompat hmn hm hn (act n x) (act m y)
    (smul_comm (p ^ (n - m)) γ (x : X)) i

end Q473.PrimeBridge
