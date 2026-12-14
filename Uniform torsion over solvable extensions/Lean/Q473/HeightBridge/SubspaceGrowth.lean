import Q473.HeightBridge.Growth

/-! # Restrict only a finite-dimensional witness to bigness -/

namespace Q473.Height.LineAtlas

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k F A : Type} [Field k] [Field F] [Algebra k F]
    (L : LineAtlas k F A) (σ : ↥L.Hyper)

private theorem subspace_kernel_lift {Y : Type} [AddCommGroup Y] [Module k Y]
    [FiniteDimensional k Y] {V W Z : Submodule k F} [FiniteDimensional k ↥V]
    (hle : V ≤ W) (ι : ↥Z →ₗ[k] ↥W) (ρ : ↥W →ₗ[k] Y)
    (he : LinearMap.range ι = LinearMap.ker ρ)
    (gap : Module.finrank k Y < Module.finrank k ↥V) :
    ∃ t : ↥Z, t.val ≠ 0 := by
  let j : ↥V →ₗ[k] ↥W := Submodule.inclusion hle
  obtain ⟨s, hs, hz⟩ := nonzero_restriction_kernel (ρ.comp j) gap
  have hrange : j s ∈ LinearMap.range ι := by
    rw [he]
    exact LinearMap.mem_ker.mpr hz
  obtain ⟨t, ht⟩ := hrange
  refine ⟨t, ?_⟩
  intro hzero
  have htzero : t = 0 := Subtype.ext hzero
  have hs' : j s = 0 := ht.symm.trans (by rw [htzero, map_zero])
  exact hs (Subtype.ext (congrArg (fun x : ↥W => x.val) hs'))

/-- Exactness is applied in the full section space only after finding a
nonzero kernel vector on the specified finite-dimensional subspace. -/
theorem twisted_of_subspace_gap (hσ : σ.val ≠ 0) {n : ℕ}
    (T : L.HyperplaneTwist σ n) (m : ℕ)
    (V : Submodule k F) [FiniteDimensional k ↥V] (hle : V ≤ L.V m)
    (gap : Module.finrank k ↥(T.target (T.q * m)) < Module.finrank k ↥V) :
    ∃ t : ↥(L.T m), L.scale m t ≠ 0 := by
  let _ : FiniteDimensional k ↥(T.target (T.q * m)) := T.finite _
  exact subspace_kernel_lift (Y := ↥(T.target (T.q * m))) (V := V)
    (W := L.V m) (Z := L.T m) hle (L.incl σ m) (T.twistedRestriction m)
    (T.exactness hσ m) gap

/-- Growth along finite-dimensional subspaces suffices. The ambient
pluricanonical spaces need no finiteness assumptions. -/
theorem twisted_of_subspace_growth (hσ : σ.val ≠ 0) (n : ℕ)
    (T : L.HyperplaneTwist σ n) {c : ℝ} (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ V : Submodule k F, FiniteDimensional k ↥V ∧
      c * (m : ℝ) ^ (n+1) ≤ Module.finrank k ↥V ∧ V ≤ L.V m) :
    ∃ m : ℕ, 0 < m ∧ ∃ t : ↥(L.T m), L.scale m t ≠ 0 := by
  obtain ⟨C, hC⟩ := hilbert_monomial_bound T.polynomial n T.q T.degree T.positive
  obtain ⟨start, heval⟩ := T.hilbert
  obtain ⟨threshold, hthreshold⟩ := exists_nat_gt (C / c)
  obtain ⟨m, hm, V, hV, lower, hle⟩ := big (max start (threshold + 1))
  have hstart : start ≤ m := (le_max_left _ _).trans hm
  have ht : threshold + 1 ≤ m := (le_max_right _ _).trans hm
  have hmpos : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) ht
  have hreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  have ht' : (threshold : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_succ_le ht)
  have hcoeff : C < (m : ℝ) * c :=
    (div_lt_iff₀ hc).mp (lt_of_lt_of_le hthreshold ht')
  have hscale : m ≤ T.q * m := by
    simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ T.q from T.positive)
  have gap : (Module.finrank k ↥(T.target (T.q * m)) : ℝ) < Module.finrank k ↥V := by
    calc
      (Module.finrank k ↥(T.target (T.q * m)) : ℝ) ≤
          T.polynomial.eval ((T.q : ℝ) * m) := by
        simpa only [Nat.cast_mul] using heval _ (hstart.trans hscale)
      _ ≤ C * (m : ℝ) ^ n := hC m hmpos
      _ < ((m : ℝ) * c) * (m : ℝ) ^ n :=
        mul_lt_mul_of_pos_right hcoeff (pow_pos hreal n)
      _ = c * (m : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ (Module.finrank k ↥V : ℝ) := lower
  let _ : FiniteDimensional k ↥V := hV
  exact ⟨m, hmpos, L.twisted_of_subspace_gap σ hσ T m V hle (Nat.cast_lt.mp gap)⟩

end Q473.Height.LineAtlas
