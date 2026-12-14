import Q476.ClosureRatioUpper

namespace Q476.Algo
open MvPolynomial
open scoped IntermediateField
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {K : Type u} [Field K] {d : ℕ}

theorem cone_generated (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] :
    IntermediateField.adjoin K (Set.range fun j => GeomPencilSpace.image I (X j)) = ⊤ := by
  let R := MvPolynomial (Fin d) K ⧸ I
  let E := FractionRing R
  let φ : MvPolynomial (Fin d) K →ₐ[K] E :=
    (IsScalarTower.toAlgHom K R E).comp (Ideal.Quotient.mkₐ K I)
  let S := IntermediateField.adjoin K (Set.range fun j => GeomPencilSpace.image I (X j))
  have mem (p : MvPolynomial (Fin d) K) : φ p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change φ (algebraMap K _ a) ∈ S
      rw [φ.commutes]
      exact S.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul]
      exact S.mul_mem hp (IntermediateField.subset_adjoin K _ ⟨j,rfl⟩)
  have ringMem (a : R) : algebraMap R E a ∈ S := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    exact mem p
  apply top_le_iff.mp
  intro x _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := R) x
  exact S.div_mem (ringMem a) (ringMem b)

theorem ratios_generate {F : Type u} [Field F] [Algebra K F] (x : Fin d → F)
    (gen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (i : Fin d) (hi : x i ≠ 0) :
    let E := IntermediateField.adjoin K (Set.range fun j => x j / x i)
    IntermediateField.adjoin E {x i} = ⊤ := by
  let E := IntermediateField.adjoin K (Set.range fun j => x j / x i)
  let A := IntermediateField.adjoin E {x i}
  have sub : IntermediateField.adjoin K (Set.range x) ≤ A.restrictScalars K := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    have hx : x j / x i ∈ E := IntermediateField.subset_adjoin K _ ⟨j,rfl⟩
    have hr : x j / x i ∈ A := A.algebraMap_mem ⟨_,hx⟩
    have hm : x i ∈ A := IntermediateField.mem_adjoin_simple_self E (x i)
    change x j ∈ A
    simpa only [div_mul_cancel₀ (x j) hi] using A.mul_mem hr hm
  rw [gen] at sub
  exact top_le_iff.mp (fun _ _ => sub (by trivial))

theorem ratio_trdeg (J : Ideal (MvPolynomial (Fin d) K)) [J.IsPrime]
    (hj : J.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (i : Fin d) (hi : GeomPencilSpace.image J (X i) ≠ 0) (n : ℕ)
    (tr : Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ J) = (n : Cardinal) + 1) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun j =>
      GeomPencilSpace.image J (X j) / GeomPencilSpace.image J (X i))) = n := by
  let R := MvPolynomial (Fin d) K ⧸ J
  let F := FractionRing R
  let x := fun j => GeomPencilSpace.image J (X j)
  let E := IntermediateField.adjoin K (Set.range fun j => x j / x i)
  have hz : ∀ p ∈ J, aeval x p = 0 := by
    have eq : (aeval x : MvPolynomial (Fin d) K →ₐ[K] F) =
        (IsScalarTower.toAlgHom K R F).comp (Ideal.Quotient.mkₐ K J) := by
      ext j
      rw [aeval_X]
      rfl
    intro p hp
    rw [eq,AlgHom.comp_apply,show Ideal.Quotient.mkₐ K J p = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  have upper : Algebra.trdeg K E ≤ n := by
    apply Cardinal.lt_natCast_add_one_iff.mp
    rw [← tr]
    exact ratio_upper J hj x hz i hi
  have bound : Algebra.trdeg E F ≤ 1 :=
    simple_trdeg_le (x i) (ratios_generate x (cone_generated J) i hi)
  have hbase : FaithfulSMul K E :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K E).injective
  have htop : FaithfulSMul E F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E F).injective
  have full : Algebra.trdeg K E + Algebra.trdeg E F = (n : Cardinal) + 1 := by
    rw [trdeg_add_eq (A := F) K E]
    exact (GeomChartField.trdeg_fractionRing K R).trans tr
  refine le_antisymm upper ?_
  by_contra! lt
  have small := Cardinal.lt_aleph0.mp (lt_trans lt Cardinal.natCast_lt_aleph0)
  obtain ⟨m,hm⟩ := small
  have less : m < n := Nat.cast_lt.mp (hm ▸ lt)
  have hle : Algebra.trdeg K E + Algebra.trdeg E F ≤ (n : Cardinal) := by
    apply (add_le_add (le_of_eq hm) bound).trans
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr less
  rw [full] at hle
  exact (not_le_of_gt (Cardinal.lt_natCast_add_one_iff.mpr le_rfl)) hle

end Q476.Algo
