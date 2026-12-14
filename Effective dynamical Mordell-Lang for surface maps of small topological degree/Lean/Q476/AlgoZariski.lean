import Q476.AlgoNormalize

/-! Zariski topology on normalized projective coordinates.
Activate the topology and the separation instance with
`open scoped Q476.Algo.Zariski`. -/

namespace Q476.Algo

noncomputable section

def normalSubbasis (K : Type*) [Field K] (d : ℕ) : Set (Set (NormalPoint K d)) :=
  {s | ∃ (p : MvPolynomial (Fin d) K) (n : ℕ), p.IsHomogeneous n ∧
    s = {x : NormalPoint K d | MvPolynomial.eval x.val p ≠ 0}}

def normalZariski (K : Type*) [Field K] (d : ℕ) : TopologicalSpace (NormalPoint K d) :=
  TopologicalSpace.generateFrom (normalSubbasis K d)

namespace Zariski

scoped instance (priority := high) normalPointTopology {K : Type*} [Field K] {d : ℕ} :
    TopologicalSpace (NormalPoint K d) := normalZariski K d

end Zariski

open scoped Zariski

variable {K : Type*} [Field K] {d n : ℕ} {p : MvPolynomial (Fin d) K}

theorem isOpen_homogeneous_ne (hp : p.IsHomogeneous n) :
    IsOpen {x : NormalPoint K d | MvPolynomial.eval x.val p ≠ 0} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (g := normalSubbasis K d)
    ⟨p, n, hp, rfl⟩

theorem isClosed_homogeneous_zero (hp : p.IsHomogeneous n) :
    IsClosed {x : NormalPoint K d | MvPolynomial.eval x.val p = 0} :=
  ⟨isOpen_homogeneous_ne hp⟩

/-- A linear form suffices to separate two distinct normalized points. -/
theorem normalPoint_separator (x y : NormalPoint K d) (hne : x ≠ y) :
    ∃ q : MvPolynomial (Fin d) K, q.IsHomogeneous 1 ∧
      MvPolynomial.eval x.val q ≠ 0 ∧ MvPolynomial.eval y.val q = 0 := by
  classical
  obtain ⟨i, hi, _⟩ := y.property
  have sep : ∃ j, x.val j ≠ y.val j * x.val i := by
    by_contra h
    have scaled : ∀ j, x.val j = x.val i * y.val j := by
      intro j
      rw [mul_comm]
      by_contra hj
      exact h ⟨j, hj⟩
    have hn : x.val i ≠ 0 := by
      intro hz
      apply normalPoint_ne_zero x
      funext j
      rw [scaled j, hz, zero_mul, Pi.zero_apply]
    have he := decode_scaled ⟨y.val, normalPoint_ne_zero y⟩
      ⟨x.val, normalPoint_ne_zero x⟩ (x.val i) hn scaled
    rw [decode_normal, decode_normal] at he
    exact hne he.symm
  obtain ⟨j, hj⟩ := sep
  refine ⟨MvPolynomial.X j - MvPolynomial.C (y.val j) * MvPolynomial.X i,
    (MvPolynomial.isHomogeneous_X K j).sub (MvPolynomial.isHomogeneous_C_mul_X _ i),
    ?_, ?_⟩
  · simpa only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      using sub_ne_zero.mpr hj
  · simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      hi, mul_one, sub_self]

namespace Zariski

scoped instance normalPointT1 : T1Space (NormalPoint K d) := by
  apply t1Space_iff_exists_open.mpr
  intro x y hne
  obtain ⟨q, hq, hx, hy⟩ := normalPoint_separator x y hne
  exact ⟨_, isOpen_homogeneous_ne hq, hx, fun h => h hy⟩

end Zariski

/-- Relative openness on the source of the inverse image of each principal
open suffices for continuity on the given set. -/
theorem continuousOn_normalZariski {X : Type*} [TopologicalSpace X]
    {f : X → NormalPoint K d} {U : Set X}
    (h : ∀ (q : MvPolynomial (Fin d) K) (m : ℕ), q.IsHomogeneous m →
      ∃ V : Set X, IsOpen V ∧ U ∩ V = U ∩ {x | MvPolynomial.eval (f x).val q ≠ 0}) :
    ContinuousOn f U := by
  intro x hx
  apply (TopologicalSpace.tendsto_nhds_generateFrom_iff
    (g := normalSubbasis K d) (m := f) (b := f x) (f := nhdsWithin x U)).mpr
  rintro _ ⟨q, m, hq, rfl⟩ hfx
  obtain ⟨V, hV, he⟩ := h q m hq
  have hxV : x ∈ U ∩ V := by
    rw [he]
    exact ⟨hx, hfx⟩
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨V, hV.mem_nhds hxV.2, ?_⟩
  intro y hy
  have hm : y ∈ U ∩ {z | MvPolynomial.eval (f z).val q ≠ 0} := by
    rw [← he]
    exact ⟨hy.2, hy.1⟩
  exact hm.2

end

end Q476.Algo
