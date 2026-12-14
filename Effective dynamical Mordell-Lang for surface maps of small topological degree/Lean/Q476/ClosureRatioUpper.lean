import Q476.ConeDrop
import Q476.GeomPencilSpace
import Q476.GeomChartField

/-! Dehomogenizing at any nonzero coordinate removes exactly one
transcendence parameter from a homogeneous prime cone. -/
namespace Q476.Algo
open MvPolynomial
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {K F : Type u} [Field K] [Field F] [Algebra K F] {d : ℕ}

theorem trdeg_adjoin_field (K : Type u) [Field K] [Algebra K F] (s : Set F) :
    Algebra.trdeg K (IntermediateField.adjoin K s) =
      Algebra.trdeg K (Algebra.adjoin K s) := by
  have hbase : FaithfulSMul K (Algebra.adjoin K s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K _).injective
  have hz : Algebra.trdeg (Algebra.adjoin K s) (IntermediateField.adjoin K s) = 0 :=
    trdeg_eq_zero
  rw [← trdeg_add_eq (A := IntermediateField.adjoin K s) K (Algebra.adjoin K s), hz, add_zero]

theorem simple_trdeg_le (a : F) (h : IntermediateField.adjoin K {a} = ⊤) :
    Algebra.trdeg K F ≤ 1 := by
  have bound := trdeg_adjoin_field K ({a} : Set F)
  rw [h, Algebra.adjoin_singleton_eq_range_aeval] at bound
  let top : IntermediateField K F := ⊤
  have he : Algebra.trdeg K F ≤ Algebra.trdeg K top :=
    trdeg_le_of_surjective top.val (fun x => ⟨⟨x,by simp [top]⟩,rfl⟩)
  refine he.trans ?_
  unfold top
  rw [bound]
  let f : Polynomial K →ₐ[K] F := Polynomial.aeval a
  simpa only [Polynomial.trdeg_of_isDomain] using
    trdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective
theorem scaled_relations (I : Ideal (MvPolynomial (Fin d) K))
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (x : Fin d → F) (h : ∀ p ∈ I, aeval x p = 0) (a : F) :
    ∀ p ∈ I, aeval (a • x) p = 0 := by
  have ev (y : Fin d → F) (p : MvPolynomial (Fin d) K) :
      eval y (MvPolynomial.map (algebraMap K F) p) = aeval y p := by
    induction p using MvPolynomial.induction_on with
    | C b => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp]
  intro p hp
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  have hom : (MvPolynomial.map (algebraMap K F) (homogeneousComponent n p)).IsHomogeneous n := by
    intro b hb
    rw [coeff_map] at hb
    exact homogeneousComponent_isHomogeneous n p (fun hz => hb (by rw [hz,map_zero]))
  rw [← ev, hom.eval_smul, ev, h _ (homogeneousComponent_mem_of_mem hi hp n), mul_zero]

theorem ratio_upper (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (x : Fin d → F) (h : ∀ p ∈ I, aeval x p = 0)
    (i : Fin d) (hne : x i ≠ 0) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun j => x j / x i)) <
      Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ I) := by
  let y := fun j => x j / x i
  have hy : y = (x i)⁻¹ • x := by
    funext j
    simp [y, div_eq_mul_inv, mul_comm]
  let φ : MvPolynomial (Fin d) K →ₐ[K] F := aeval y
  have vanishes : ∀ p ∈ I, φ.rangeRestrict p = 0 := by
    intro p hp
    apply Subtype.ext
    change aeval y p = 0
    rw [hy]
    exact scaled_relations I hi x h _ _ hp
  let g := Ideal.Quotient.liftₐ I φ.rangeRestrict vanishes
  have surj : Function.Surjective g := by
    intro z
    obtain ⟨p,hp⟩ := φ.rangeRestrict_surjective z
    exact ⟨Ideal.Quotient.mk I p,hp⟩
  rw [trdeg_adjoin_field, Algebra.adjoin_range_eq_range_aeval]
  refine trdeg_drop_of_surjective g surj ?_
  intro inj
  have mem : X i - 1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply inj
    rw [map_zero]
    apply Subtype.ext
    change aeval y (X i - (1 : MvPolynomial (Fin d) K)) = 0
    rw [map_sub, aeval_X, map_one, show y i = 1 from div_self hne, sub_self]
  have zero := homogeneousComponent_mem_of_mem hi mem 0
  rw [map_sub, homogeneousComponent_of_mem (isHomogeneous_X K i),
    homogeneousComponent_of_mem (isHomogeneous_one (Fin d) K)] at zero
  have unit : (1 : MvPolynomial (Fin d) K) ∈ I := by
    simpa using I.neg_mem zero
  exact (inferInstance : I.IsPrime).one_notMem unit

end Q476.Algo
