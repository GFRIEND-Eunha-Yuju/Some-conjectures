import Q476.GeomPencilSpace

/-!
# Q476. Sum of the degrees of separated components

A separator contributes its own fixed degree shift. The simultaneous
restriction of the ambient piece contains a copy of the product of the
shifted component pieces. Comparing the linear terms bounds the sum.
-/

namespace Q476.GeomSumBound

open MvPolynomial GeomPencilSpace

variable {K : Type*} [Field K] {d n : ℕ}

private theorem vector_space_free (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Module.Free K V := by infer_instance

private theorem rank_comparison {U V W : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module K U] [Module K V] [Module K W] [FiniteDimensional K V]
    (f : U →ₗ[K] W) (g : V →ₗ[K] W) (hinj : Function.Injective f)
    (h : ∀ x, f x ∈ LinearMap.range g) :
    Module.finrank K U ≤ Module.finrank K V := by
  let L : U →ₗ[K] LinearMap.range g := LinearMap.codRestrict _ f h
  have hL : Function.Injective L := by
    intro x y hxy
    exact hinj (congrArg (fun z : LinearMap.range g => z.val) hxy)
  exact (LinearMap.finrank_le_finrank_of_injective (f := L) hL).trans g.finrank_range_le

/-- Choose representatives independently. A linear choice of representatives
is unnecessary because the diagonal map is defined on the quotients. -/
private theorem glue (I : Ideal (MvPolynomial (Fin d) K))
    (J : Fin n → Ideal (MvPolynomial (Fin d) K)) (hIJ : ∀ i, I ≤ J i)
    (g : Fin n → MvPolynomial (Fin d) K) (k : Fin n → ℕ)
    (hg : ∀ i, (g i).IsHomogeneous (k i) ∧ g i ∉ J i ∧ ∀ j, j ≠ i → g i ∈ J j)
    (m : ℕ) (hm : ∀ i, k i ≤ m) (v : ∀ i, ↥(piece (J i) (m - k i))) :
    ∃ z : piece I m, ∀ i, Ideal.Quotient.factorₐ K (hIJ i) z.val =
      (v i).val * Ideal.Quotient.mk (J i) (g i) := by
  classical
  have representatives (i : Fin n) :
      ∃ p : MvPolynomial (Fin d) K, p.IsHomogeneous (m - k i) ∧
        Ideal.Quotient.mk (J i) p = (v i).val :=
    Submodule.mem_map.mp (v i).property
  choose p hp using representatives
  have hsum : (∑ i, p i * g i).IsHomogeneous m := by
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    have h := (hp i).1.mul (hg i).1
    rwa [Nat.sub_add_cancel (hm i)] at h
  refine ⟨⟨Ideal.Quotient.mk I (∑ i, p i * g i),
    Submodule.mem_map.mpr ⟨_, hsum, rfl⟩⟩, ?_⟩
  intro i
  change Ideal.Quotient.factorₐ K (hIJ i) (Ideal.Quotient.mk I (∑ j, p j * g j)) = _
  rw [Ideal.Quotient.factorₐ_apply_mk, map_sum, Finset.sum_eq_single i]
  · rw [map_mul, (hp i).2]
  · intro j _ hji
    have hz : Ideal.Quotient.mk (J i) (g j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((hg j).2.2 i (Ne.symm hji))
    rw [map_mul, hz, mul_zero]
  · simp

/-- Compare simultaneous restriction with componentwise injections before
specializing the vector spaces to polynomial quotient rings. -/
private theorem product_rank {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U W : Fin n → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (r : ∀ i, V →ₗ[K] W i) (f : ∀ i, U i →ₗ[K] W i)
    (hf : ∀ i, Function.Injective (f i))
    (h : ∀ v : (∀ i, U i), ∃ z : V, ∀ i, r i z = f i (v i)) :
    (∑ i, Module.finrank K (U i)) ≤ Module.finrank K V := by
  let restriction : V →ₗ[K] (∀ i, W i) := LinearMap.pi r
  let diagonal : (∀ i, U i) →ₗ[K] (∀ i, W i) :=
    { toFun := fun v i => f i (v i)
      map_add' := fun v w => funext fun i => map_add (f i) (v i) (w i)
      map_smul' := fun a v => funext fun i => map_smul (f i) a (v i) }
  have hinj : Function.Injective diagonal := by
    intro v w heq
    funext i
    exact hf i (congrFun heq i)
  have hmem : ∀ v, diagonal v ∈ LinearMap.range restriction := by
    intro v
    obtain ⟨z, hz⟩ := h v
    exact ⟨z, funext hz⟩
  letI : ∀ i, Module.Free K (U i) := fun i => vector_space_free K (U i)
  exact (Module.finrank_pi_fintype K (M := U)).symm.trans_le
    (rank_comparison diagonal restriction hinj hmem)

set_option maxHeartbeats 600000 in
/-- A finite-degree inequality valid as soon as every shift fits. -/
theorem shifted_sum_le (I : Ideal (MvPolynomial (Fin d) K))
    (J : Fin n → Ideal (MvPolynomial (Fin d) K)) [∀ i, (J i).IsPrime]
    (hIJ : ∀ i, I ≤ J i) (g : Fin n → MvPolynomial (Fin d) K) (k : Fin n → ℕ)
    (hg : ∀ i, (g i).IsHomogeneous (k i) ∧ g i ∉ J i ∧ ∀ j, j ≠ i → g i ∈ J j)
    (m : ℕ) (hm : ∀ i, k i ≤ m) :
    (∑ i, Module.finrank K (piece (J i) (m - k i))) ≤ Module.finrank K (piece I m) := by
  let restriction (i : Fin n) : piece I m →ₗ[K] (MvPolynomial (Fin d) K ⧸ J i) :=
    (Ideal.Quotient.factorₐ K (hIJ i)).toLinearMap.comp (piece I m).subtype
  let scale (i : Fin n) : piece (J i) (m - k i) →ₗ[K] (MvPolynomial (Fin d) K ⧸ J i) :=
    { toFun := fun v => v.val * Ideal.Quotient.mk (J i) (g i)
      map_add' := fun v w => add_mul v.val w.val (Ideal.Quotient.mk (J i) (g i))
      map_smul' := fun a v => smul_mul_assoc a v.val (Ideal.Quotient.mk (J i) (g i)) }
  have hinj (i : Fin n) : Function.Injective (scale i) := by
    intro v w h
    have hn : Ideal.Quotient.mk (J i) (g i) ≠ 0 :=
      fun hz => (hg i).2.1 (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    change v.val * Ideal.Quotient.mk (J i) (g i) = w.val * Ideal.Quotient.mk (J i) (g i) at h
    exact Subtype.ext (mul_right_cancel₀ hn h)
  letI : ∀ i, Module.Finite K ↥(piece (J i) (m - k i)) :=
    fun i => GeomPencilSpace.instFinitePiece (J i) (m - k i)
  exact product_rank (K := K) (V := ↥(piece I m))
    (fun i => ↥(piece (J i) (m - k i))) (fun i => MvPolynomial (Fin d) K ⧸ J i)
    restriction scale hinj (glue I J hIJ g k hg m hm)

private theorem leading_le {D B : ℕ} (e b : ℝ) (N : ℕ)
    (h : ∀ m : ℕ, N ≤ m → (D : ℝ) * m + e ≤ (B : ℝ) * m + b) :
    D ≤ B := by
  by_contra! hgt
  have pos : 0 < (D : ℝ) - B := sub_pos.mpr (Nat.cast_lt.mpr hgt)
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - e) / ((D : ℝ) - B))
  have hk' : (k : ℝ) ≤ ((k + N : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have hlarge := (div_lt_iff₀ pos).mp (hk.trans_le hk')
  linarith only [h (k + N) (by omega), hlarge]

/-- The sum of the component slopes is at most the ambient slope bound. -/
theorem total_degree_le (I : Ideal (MvPolynomial (Fin d) K))
    (J : Fin n → Ideal (MvPolynomial (Fin d) K)) [∀ i, (J i).IsPrime]
    (hIJ : ∀ i, I ≤ J i)
    (hsep : ∀ i, ∃ g : MvPolynomial (Fin d) K, ∃ m : ℕ,
      g.IsHomogeneous m ∧ g ∉ J i ∧ ∀ j, j ≠ i → g ∈ J j)
    (D : Fin n → ℕ) (e : Fin n → ℝ)
    (hilbert : ∀ i, ∃ N : ℕ, ∀ m ≥ N, (Module.finrank K (piece (J i) m) : ℝ) =
      D i * (m : ℝ) + e i)
    (B : ℕ) (b : ℝ)
    (upper : ∃ N : ℕ, ∀ m ≥ N, (Module.finrank K (piece I m) : ℝ) ≤ B * (m : ℝ) + b) :
    (∑ i, D i) ≤ B := by
  classical
  choose g k hg using hsep
  choose N hN using hilbert
  obtain ⟨M, hM⟩ := upper
  apply leading_le (∑ i, (e i - D i * (k i : ℝ))) b (M + ∑ i, (k i + N i))
  intro m hm
  have hlarge (i : Fin n) : k i + N i ≤ m := by
    have hi : k i + N i ≤ ∑ j, (k j + N j) :=
      Finset.single_le_sum (f := fun j => k j + N j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hk (i : Fin n) : k i ≤ m := (Nat.le_add_right _ _).trans (hlarge i)
  calc
    _ = ∑ i, ((D i : ℝ) * m + (e i - D i * (k i : ℝ))) := by
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_add_distrib]
    _ = ∑ i, (Module.finrank K (piece (J i) (m - k i)) : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : N i ≤ m - k i := by have := hlarge i; omega
      rw [hN i _ hi, Nat.cast_sub (hk i)]
      ring
    _ ≤ (Module.finrank K (piece I m) : ℝ) := by
      exact_mod_cast shifted_sum_le I J hIJ g k hg m hk
    _ ≤ _ := hM m (by omega)

end Q476.GeomSumBound
