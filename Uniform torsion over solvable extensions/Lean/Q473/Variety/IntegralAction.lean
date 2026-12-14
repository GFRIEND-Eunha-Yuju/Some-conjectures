import Q473.Variety.CompatibleMatrix
import Q473.Variety.IntegralDetection
import Q473.Variety.MatrixSum
import Q473.PrimeBridge.TorusDatum

noncomputable section
namespace Q473.Variety
open Q473.Main Q473.ModelBridge Q473.PrimeBridge

variable {g d : ℕ} {K : Type} [Field K]

/-- Individual integral lifts in a single choice of torus coordinates.
No algebraic compatibility between these lifts is assumed. -/
def HasIntegralTorusAction (A : AbelianVariety K) : Prop :=
  ∃ (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle)),
    ∀ f : ↥(geometricEndRing A), ∃ M : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ,
    ∀ x : A.Points, ∀ a,
      e (A.toComplex ι (f.val x)) a = ∑ b, M a b • e (A.toComplex ι x) b

abbrev IntegralTorusAction (i : Member g d) := HasIntegralTorusAction i.variety

variable {A : AbelianVariety K} (ι : AlgebraicClosure K →+* ℂ)
  (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle))

/-- Being known on the algebraic points suffices for integral uniqueness. -/
theorem torus_matrix_unique (f : ↥(geometricEndRing A))
    (M N : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ)
    (hm : ∀ x : A.Points, ∀ a,
      e (A.toComplex ι (f.val x)) a = ∑ b, M a b • e (A.toComplex ι x) b)
    (hn : ∀ x : A.Points, ∀ a,
      e (A.toComplex ι (f.val x)) a = ∑ b, N a b • e (A.toComplex ι x) b) :
    M = N := by
  apply integral_matrix_ext
  intro n hnpos z
  obtain ⟨x, rfl⟩ := (A.divisionEquiv ι e n hnpos).surjective z
  let y : ↥(division A.Points n) := ⟨f.val x.val, by
    change n • f.val x.val = 0
    rw [← map_nsmul, show n • x.val = 0 from x.property, map_zero]⟩
  exact (A.divisionEquiv_matrix ι e M n hnpos x y (hm x.val)).trans
    (A.divisionEquiv_matrix ι e N n hnpos x y (hn x.val)).symm

/-- Integral lifts preserve the ring operations by uniqueness. -/
theorem faithful_matrix_action (h : HasIntegralTorusAction A) :
    ∃ (ι : AlgebraicClosure K →+* ℂ)
      (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle))
      (ρ : ↥(geometricEndRing A) →+* Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ),
      Function.Injective ρ ∧ ∀ (f : ↥(geometricEndRing A)) (x : A.Points) a,
        e (A.toComplex ι (f.val x)) a = ∑ b, ρ f a b • e (A.toComplex ι x) b := by
  obtain ⟨ι, e, h⟩ := h
  choose M hm using h
  have hzero : M 0 = 0 := by
    refine torus_matrix_unique (A := A) ι e 0 _ _ (hm 0) ?_
    intro x a
    change e (A.toComplex ι 0) a = _
    simp
  have hone : M 1 = 1 := by
    refine torus_matrix_unique (A := A) ι e 1 _ _ (hm 1) ?_
    intro x a
    change e (A.toComplex ι x) a = _
    simp [Matrix.one_apply, ite_smul]
  have hadd : ∀ f g, M (f + g) = M f + M g := by
    intro f g
    refine torus_matrix_unique (A := A) ι e (f + g) _ _ (hm _) ?_
    intro x a
    change e (A.toComplex ι (f.val x + g.val x)) a = _
    simp only [map_add, Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    rw [hm f, hm g]
  have hmul : ∀ f g, M (f * g) = M f * M g := by
    intro f g
    refine torus_matrix_unique (A := A) ι e (f * g) _ _ (hm _) ?_
    intro x a
    change e (A.toComplex ι (f.val (g.val x))) a = _
    rw [hm f, integral_matrix_sum_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg (fun z => M f a b • z) (hm g x b)
  have hi : Function.Injective M := by
    intro f g heq
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    apply A.toComplex_injective ι
    apply e.injective
    funext a
    exact (hm f x a).trans ((congrArg
      (fun N : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ =>
        ∑ b, N a b • e (A.toComplex ι x) b) heq).trans (hm g x a).symm)
  let ρ : ↥(geometricEndRing A) →+* Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ :=
    { toFun := M
      map_one' := hone
      map_zero' := hzero
      map_add' := hadd
      map_mul' := hmul }
  exact ⟨ι, e, ρ, hi, hm⟩

end Q473.Variety
