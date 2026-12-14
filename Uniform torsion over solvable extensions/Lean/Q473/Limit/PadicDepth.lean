import Q473.Limit.PadicAction
import Q473.Limit.PadicBlocks
import Q473.Limit.Uniform

/-! Uniform depth for the standard p-adic lattice, with all residue actions
and the embedding into the algebraic closure constructed from coordinates. -/

namespace Q473.Limit

open Q473.Rank

private theorem padic_action_linear {p : ℕ} [Fact p.Prime] {N G : Type*}
    [Fintype N] [SMul G ↥(padicLattice p N)] (M : G → N → N → ℚ_[p])
    (hact : ∀ (g : G) (x : ↥(padicLattice p N)) (a : N),
      (g • x : ↥(padicLattice p N)).val a = ∑ b, M g a b * x.val b)
    (g : G) : ∃ f : (N → ℚ_[p]) →ₗ[ℚ_[p]] (N → ℚ_[p]),
      ∀ x : ↥(padicLattice p N), (g • x : ↥(padicLattice p N)).val = f x.val := by
  refine ⟨{ toFun := fun v a => ∑ b, M g a b * v b
            map_add' := ?_
            map_smul' := ?_ }, fun x => funext (hact g x)⟩
  · intro x y
    funext a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c x
    funext a
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

/-- In a fixed integral model the depth of a primitive vector fixed by the
h-th derived group is bounded uniformly over the original family. -/
theorem uniform_depth_of_padic_integral_model
    {p : ℕ} [Fact p.Prime] {N σ : Type} [Fintype N] [Fintype σ] [DecidableEq N]
    {L : Type} [Field L] [Algebra ℚ_[p] L] [CharZero L]
    [IsAlgClosed L] [Algebra.IsAlgebraic ℚ_[p] L]
    [TopologicalSpace L] [T2Space L] [ContinuousMul L]
    {O : Type} [CommRing O] [TopologicalSpace O] [CompactSpace O]
    (A : σ → Matrix N N ℤ)
    (hsplit : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : σ → F),
      HasRepeatedBlocks (linComb A y))
    (φ : O →+* ℚ_[p]) (hφ : Continuous φ)
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MulAction G ↥(padicLattice p N)] [ContinuousSMul G ↥(padicLattice p N)]
    [FaithfulSMul G ↥(padicLattice p N)]
    (τ : G →* ((N → L) ≃ₗ[L] (N → L))) (M : G → N → N → ℚ_[p])
    (hM : ∀ g x a, τ g x a = ∑ b, algebraMap ℚ_[p] L (M g a b) * x b)
    (hcont : ∀ x, Continuous fun g => τ g x)
    (hact : ∀ (g : G) (x : ↥(padicLattice p N)) (a : N),
      (g • x : ↥(padicLattice p N)).val a = ∑ b, M g a b * x.val b)
    (hT : ∀ (r : ℕ) (c : Fin r → Fin r → σ → O), Set.MapsTo (integralBlockAction A φ c)
      (padicLattice p (Fin r × N)) (padicLattice p (Fin r × N)))
    (family : Set (Subgroup G))
    (hbound : ∀ (r : ℕ) (W : Submodule ℚ_[p] (Fin r × N → ℚ_[p])) (B : ℕ),
      letI := padicBlockAction p N G r
      ∃ b : ℕ, ∀ H ∈ family, ∀ U : Subgroup G, U ≤ H →
      0 < U.relIndex H → U.relIndex H ≤ B → ∀ k : ℕ,
      let S := thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) k
      (∀ g ∈ U, Set.MapsTo (g • ·) S S) →
      ∃ c, (∀ x ∈ S, ∃ y, (latticeBlockAction A φ _ (hT r) c y : Fin r × N → ℚ_[p]) =
        (p : ℚ_[p]) ^ b • (x : Fin r × N → ℚ_[p])) ∧
        Set.range (latticeBlockAction A φ _ (hT r) c) ⊆ S)
    (h : ℕ) :
    ∃ B : ℕ, ∀ H ∈ family, ∀ x : ↥(padicLattice p N), padicReduction p N 1 x ≠ 0 →
      ∀ n : ℕ, (∀ g ∈ Subgroup.derivedSeries H h,
        padicReduction p N n ((g : G) • x) = padicReduction p N n x) → n ≤ B := by
  classical
  have hc : IsCompact (padicLattice p N) := isCompact_closedBall _ _
  letI : CompactSpace ↥(padicLattice p N) := isCompact_iff_compactSpace.mp hc
  letI : ∀ k : ℕ, NeZero (p ^ k) := fun k => ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ρ, hanti, hker, hsep, heqv⟩ :=
    exists_padicReduction_action p N (padic_action_linear M hact)
  let e (x : ↥(padicLattice p N)) (a : N) := algebraMap ℚ_[p] L (x.val a)
  have he (g : G) (x : ↥(padicLattice p N)) : e (g • x) = τ g (e x) := by
    funext a
    unfold e
    rw [hM, hact, map_sum]
    exact Finset.sum_congr rfl fun b _ => map_mul _ _ _
  let zero : ↥(padicLattice p N) := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have he0 (x : ↥(padicLattice p N)) (hx : x ≠ zero) : e x ≠ 0 := by
    intro heq
    apply hx
    apply Subtype.ext
    funext a
    change x.val a = 0
    apply (algebraMap ℚ_[p] L).injective
    rw [map_zero]
    exact congrFun heq a
  have hz : padicReduction p N 1 zero = 0 := by
    funext i
    change PadicInt.toZModPow 1 (0 : ℤ_[p]) = 0
    exact map_zero _
  obtain ⟨B, hb⟩ := uniform_depth_of_integral_model A hsplit φ hφ
    ρ (padicReduction p N) (fun k => isClosed_fiber_of_isClosed_ker (ρ k) (hker k))
    (isClosed_padicReduction_fiber p N) (padicReduction_ext p N) heqv
    (fun _ _ hle x y heq => padicReduction_compatible p N hle x y heq)
    hanti hsep τ M hM hcont zero e he he0
    (padicBlockAction p N G) (residueBlockAction p N (fun k => Equiv.Perm (N → ZMod (p ^ k))))
    (padicBlockAction_eqv p N ρ heqv) (padicBlockAction_apply p N M hact)
    hT family hbound h
  exact ⟨B, fun H hH x hx => hb H hH x (by rwa [hz])⟩

end Q473.Limit
