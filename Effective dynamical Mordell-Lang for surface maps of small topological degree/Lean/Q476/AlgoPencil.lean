import Q476.AlgoZariski
import Q476.GeomPencilForms
import Q476.GeomPencilAssembly

/-! Bounded-degree separation on the normalized projective model of a curve. -/

namespace Q476.Algo

open MvPolynomial GeomPencil
open scoped Q476.Algo.Zariski

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {d : ℕ}

theorem normal_minor (x y : NormalPoint K d) (hne : x ≠ y) :
    ∃ i j, x.val i * y.val j ≠ x.val j * y.val i := by
  classical
  obtain ⟨i, hi, _⟩ := y.property
  by_contra no
  have scaled : ∀ j, x.val j = x.val i * y.val j := by
    intro j
    have he : x.val j * y.val i = x.val i * y.val j :=
      not_not.mp (fun h => no ⟨j, i, h⟩)
    simpa only [hi, mul_one] using he
  have hn : x.val i ≠ 0 := by
    intro hz
    apply normalPoint_ne_zero x
    funext j
    rw [scaled j, hz, zero_mul, Pi.zero_apply]
  have he := decode_scaled ⟨y.val, normalPoint_ne_zero y⟩
    ⟨x.val, normalPoint_ne_zero x⟩ (x.val i) hn scaled
  rw [decode_normal, decode_normal] at he
  exact hne he.symm

theorem normal_linear_zeros_finite (C : Set (NormalPoint K d))
    (closed : IsClosed C)
    (proper : ∀ S : Set (NormalPoint K d), S ⊆ C → IsClosed S → S ≠ C → S.Finite)
    (L : Module.Dual K (Fin d → K)) (hn : ∃ z : C, L z.val.val ≠ 0) :
    {z : C | L z.val.val = 0}.Finite := by
  have hc : IsClosed {z : NormalPoint K d | L z.val = 0} := by
    simpa only [eval_linearPolynomial] using
      (isClosed_homogeneous_zero (homogeneous_linearPolynomial L))
  have fin : (C ∩ {z : NormalPoint K d | L z.val = 0}).Finite := by
    apply proper _ Set.inter_subset_left (closed.inter hc)
    intro he
    obtain ⟨z, hz⟩ := hn
    have hm : z.val ∈ C ∩ {w : NormalPoint K d | L w.val = 0} := by
      rw [he]
      exact z.property
    exact hz hm.2
  have hf : ((fun z : C => z.val) ⁻¹' (C ∩ {w : NormalPoint K d | L w.val = 0})).Finite :=
    fin.preimage Subtype.val_injective.injOn
  apply hf.subset
  intro z hz
  exact ⟨z.property, hz⟩

/-- If two linear forms do not vanish together on the projective curve,
any common zero in its affine cone is the vertex. -/
theorem normal_pencil_zero_locus (C : Set (NormalPoint K d))
    (I : Ideal (MvPolynomial (Fin d) K))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (locus : ∀ z : NormalPoint K d, z ∈ C ↔ z.val ∈ zeroLocus K I)
    (L M : Module.Dual K (Fin d → K))
    (noBase : ∀ z : C, L z.val.val ≠ 0 ∨ M z.val.val ≠ 0) :
    zeroLocus K (I ⊔ Ideal.span {linearPolynomial L, linearPolynomial M}) ⊆ {0} := by
  classical
  intro q hq
  apply Set.mem_singleton_iff.mpr
  by_contra hn
  have inc : I ≤ I ⊔ Ideal.span {linearPolynomial L, linearPolynomial M} := le_sup_left
  have incForms : Ideal.span {linearPolynomial L, linearPolynomial M} ≤
      I ⊔ Ideal.span {linearPolynomial L, linearPolynomial M} := le_sup_right
  have onCone : q ∈ zeroLocus K I := fun G hG => hq G (inc hG)
  have hL : L q = 0 := by
    rw [← eval_linearPolynomial]
    exact hq (linearPolynomial L) (incForms (Ideal.subset_span (by simp)))
  have hM : M q = 0 := by
    rw [← eval_linearPolynomial]
    exact hq (linearPolynomial M) (incForms (Ideal.subset_span (by simp)))
  have scale : (decode ⟨q, hn⟩).val = (q (pivot ⟨q, hn⟩))⁻¹ • q := by
    funext j
    change q j / q (pivot ⟨q, hn⟩) = (q (pivot ⟨q, hn⟩))⁻¹ * q j
    rw [div_eq_mul_inv, mul_comm]
  have mem : decode ⟨q, hn⟩ ∈ C := by
    apply (locus _).mpr
    rw [scale]
    exact GeomPencilTransfer.cone_of_homogeneous I hI q onCone _
  have pair : L (decode ⟨q, hn⟩).val ≠ 0 ∨ M (decode ⟨q, hn⟩).val ≠ 0 :=
    noBase ⟨_, mem⟩
  rw [scale, map_smul, map_smul, hL, hM, smul_zero] at pair
  exact pair.elim (fun h => h rfl) (fun h => h rfl)

variable [IsAlgClosed K] [Infinite K]

/-- Exact degree given by the Hilbert slope of the homogeneous coordinate ring.
The locus hypothesis is stated only on normalized projective representatives. -/
theorem normal_separator_exact (C : Set (NormalPoint K d))
    (closed : IsClosed C)
    (proper : ∀ S : Set (NormalPoint K d), S ⊆ C → IsClosed S → S ≠ C → S.Finite)
    (inf : C.Infinite) (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (htr : Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ I) = 2)
    (locus : ∀ z : NormalPoint K d, z ∈ C ↔ z.val ∈ zeroLocus K I)
    (D : ℕ) (e : ℝ) (hilbert : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (GeomPencilSpace.piece I n) : ℝ) = (D : ℝ) * n + e)
    (p : NormalPoint K d) (outside : p ∉ C) :
    ∃ F : MvPolynomial (Fin d) K, F.IsHomogeneous D ∧ eval p.val F ≠ 0 ∧
      ∀ q ∈ C, eval q.val F = 0 := by
  classical
  haveI : Infinite C := Set.infinite_coe_iff.mpr inf
  have external : ∃ H ∈ I, eval p.val H ≠ 0 := by
    by_contra h
    apply outside
    apply (locus p).mpr
    intro H hH
    change eval p.val H = 0
    exact not_not.mp (fun hn => h ⟨H, hH, hn⟩)
  obtain ⟨H, hH, hp⟩ := external
  have vanish : ∀ (z : C) (s : K), eval (s • z.val.val) H = 0 := by
    intro z s
    exact GeomPencilTransfer.cone_of_homogeneous I hI z.val.val
      ((locus z.val).mp z.property) s H hH
  obtain ⟨A, L, M, hA, hL, hM, noBase, _⟩ := GeomPencil.exists_pencil
    (fun z : C => z.val.val) p.val
    (fun z => normal_minor z.val p (fun he => outside (he ▸ z.property)))
    (fun z w hw => normal_minor z.val w.val (fun he => hw (Subtype.ext he.symm)))
    (normal_linear_zeros_finite C closed proper) (normalPoint_ne_zero p) H vanish hp
  obtain ⟨F, hF, hFp, hFC⟩ := GeomPencilAssembly.separator_exact I hI htr p.val
    (linearPolynomial A) (linearPolynomial L) (linearPolynomial M)
    (homogeneous_linearPolynomial A) (homogeneous_linearPolynomial L)
    (homogeneous_linearPolynomial M)
    (by simpa only [eval_linearPolynomial] using hA)
    (by simpa only [eval_linearPolynomial] using hL)
    (by simpa only [eval_linearPolynomial] using hM)
    (normal_pencil_zero_locus C I hI locus L M noBase) D e hilbert
  exact ⟨F, hF, hFp, fun q hq => hFC q.val ((locus q).mp hq)⟩

end Q476.Algo
