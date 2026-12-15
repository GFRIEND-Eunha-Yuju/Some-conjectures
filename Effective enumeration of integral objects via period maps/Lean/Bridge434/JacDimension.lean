import JacKernel
import JacNullity
import JacTangentDim
import JacPatchDual
import JacPatchTangent

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry MvPolynomial

namespace Bridge434.Jac

variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {X : Scheme.{0}} {π : X ⟶ Sp k} {n : ℕ} {ι : Type} [Fintype ι]
    (P : Patch π) (g : ι → MvPolynomial (Fin P.n) k)
    (hg : Ideal.span (Set.range g) = P.ideal)
    (y : X.pt F) (hy : π.pt y = Sp.pt (algebraMap k F)) (hu : y.support ∈ P.U)

include hg hy hu in
theorem patch_gradient_kernel (w : Fin P.n → F) :
    (gradientMatrix g (P.ev y)).mulVec w = 0 ↔
    ∃ v : π.Tangent y, π.tangentEval y (fun i => P.z i y.support) v = w := by
  have hzero : ∀ i, aeval (P.ev y) (g i) = 0 := by
    have hk : P.ideal ≤ RingHom.ker (aeval (P.ev y)) :=
      (P.ideal_le_ker_iff _).mpr ⟨y, hy, hu, rfl⟩
    rw [← hg] at hk
    exact fun i => hk (Ideal.subset_span (Set.mem_range_self i))
  constructor
  · intro hw
    have hd := (dual_vanishing_iff g (P.ev y) w).mpr ⟨hzero, hw⟩
    have hk : P.ideal ≤ RingHom.ker (aeval (dualPoint (P.ev y) w)) := by
      rw [← hg]
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hd i
    obtain ⟨v, hv⟩ := exists_patch_tangent P y hu hy w hk
    exact ⟨v, funext hv⟩
  · rintro ⟨v, rfl⟩
    have hk := patch_dual_ker P y hy hu v
    rw [← hg] at hk
    exact ((dual_vanishing_iff g (P.ev y) _).mp
      (fun i => hk (Ideal.subset_span (Set.mem_range_self i)))).2

include hg hy hu in
theorem patch_gradient_rank (h : SmoothN π n) :
    (gradientMatrix g (P.ev y)).rank + n = P.n := by
  obtain ⟨e⟩ := patch_tangent_equiv P h hu
  letI : FiniteDimensional F (π.Tangent y) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hr := rank_add_tangent_finrank (gradientMatrix g (P.ev y))
    (π.tangentEval y (fun i => P.z i y.support))
    (patch_tangent_injective P hu) (patch_gradient_kernel P g hg y hy hu)
  rw [patch_tangent_finrank P h hu, Fintype.card_fin] at hr
  exact hr

include hg hy hu in
theorem patch_gradient_minor (h : SmoothN π n) :
    ∃ a : Fin (P.n - n) → ι, ∃ b : Fin (P.n - n) → Fin P.n,
      aeval (P.ev y) (minorPoly g a b) ≠ 0 := by
  have hr := patch_gradient_rank P g hg y hy hu h
  obtain ⟨a, b, hm⟩ := (le_rank_iff_exists_minor (gradientMatrix g (P.ev y))
    (P.n - n)).mp (by omega)
  exact ⟨a, b, by rw [aeval_minorPoly]; exact hm⟩

end Bridge434.Jac
