import Q476.GeomGaloisTriple
import Q476.NormalNoetherian

/-! A proper exceptional hypersurface over the ground field.
Only legal zeros must be contained in the hypersurface. The homogeneous
equation is chosen before its coefficients are projected. -/

namespace Q476.GeomProjected

open Algo GeomGaloisTriple GeomLegalException GeomKernelHeight GeomLegalGraph
open MvPolynomial
open scoped Q476.Algo.Zariski

variable {K L : Type*} [Field K] [CharZero K] [Field L] [DecidableEq L]
    [Algebra K L] [IsAlgClosure K L] {d t : ℕ}
    {charts : List (Fin d → PolyExpr (Fin d) K)} {components : Fin t → DNF (Fin d) L}

theorem map_degree {ι : Type*} {p : MvPolynomial ι K} :
    (MvPolynomial.map (algebraMap K L) p).support ⊆ p.support := by
  intro a ha
  rw [mem_support_iff, coeff_map] at ha
  exact mem_support_iff.mpr fun h => ha (by rw [h,map_zero])

theorem equation (g : ProjectiveLoci (charts.map (mapChart (algebraMap K L))) components)
    (S : DNF (Fin d) K)
    (surface : ∀ p, p ∈ g.surface ↔ DNF.Holds (DNF.baseChange (algebraMap K L) S) p.val)
    (k m b : ℕ) (P : GeomArithmeticBridge.Vector K d 2)
    (degree : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (P j) m ![b,1])
    (u : legal g k) (j₀ : Fin d)
    (hu : vector (extend K L P) (ends g k u) (middle g k u) j₀ ≠ 0) :
    ∃ F : MvPolynomial (Fin d) K, ∃ n,
      F.IsHomogeneous n ∧ eval u.val.val (MvPolynomial.map (algebraMap K L) F) ≠ 0 ∧
      ∀ z : legal g k, vector (extend K L P) (ends g k z) (middle g k z) = 0 →
        eval z.val.val (MvPolynomial.map (algebraMap K L) F) = 0 := by
  have hd : ∀ i, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d)
      (extend K L P i) m ![b,1] := fun i a ha => degree i a (map_degree ha)
  have outside : u.val ∉ bad g k (extend K L P) := fun h =>
    hu (congrFun ((mem_bad_iff g k _ hd u).mp h) j₀)
  obtain ⟨f,n,hf,hp,hzero⟩ := homogeneous_neighbourhood
    (bad_closed g k (extend K L P)).isOpen_compl u.val outside
  obtain ⟨T,hT⟩ := LocalCharts.exists_project_outside K (RingHom.ker (eval u.val.val)) f hp
  refine ⟨GeomCoefficientDescent.project T f, n, ?_, hT, ?_⟩
  · intro a ha
    exact hf (mem_support_iff.mp
      (GeomCoefficientDescent.support_project_subset T f (mem_support_iff.mpr ha)))
  intro z hz
  apply GeomGaloisProjection.eval_project_zero
  intro σ
  obtain ⟨w, hw, hx, hy⟩ := conjugate g S surface k z σ
  have heq : GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d)
      (ends g k w) (middle g k w) =
      σ ∘ GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d)
        (ends g k z) (middle g k z) := by
    funext a
    rcases a with ⟨i,j⟩ | j
    · exact hx i j
    · exact hy j
  have vanishes : vector (extend K L P) (ends g k w) (middle g k w) = 0 := by
    funext i
    have h := congrFun hz i
    change eval (GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d)
      (ends g k z) (middle g k z)) (MvPolynomial.map (algebraMap K L) (P i)) = 0 at h
    unfold vector extend
    rw [heq, eval_map]
    rw [eval_map] at h
    have mapped := congrArg σ h
    rw [map_zero] at mapped
    have comm : ∀ x : Algo.VectorCert.Vars 2 d → L,
        σ (aeval x (P i)) = aeval (σ ∘ x) (P i) :=
      fun x => MvPolynomial.comp_aeval_apply x σ.toAlgHom (P i)
    exact (comm _).symm.trans mapped
  rw [← hw]
  exact hzero w.val (fun h => h ((mem_bad_iff g k _ hd w).mpr vanishes))

end Q476.GeomProjected
