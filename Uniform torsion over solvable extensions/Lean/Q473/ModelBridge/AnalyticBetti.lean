import Q473.Variety.Analytic

/-! Choose the analytic uniformisation only once. The matrix action on
homology and the action on every division subgroup use that same torus. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.ModelBridge

open Q473.Main Q473.Variety Q473.PrimeBridge

variable {K : Type} [Field K] {A : AbelianVariety K}

/-- A character matrix in the prescribed analytic coordinates. -/
private theorem analytic_matrix (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (he : letI := A.analyticTopology ι
          Continuous e ∧ Continuous e.symm)
    (F : GeometricEndFamily A) :
    ∃ M : Matrix (Fin (2 * A.dim)) (Fin (2 * A.dim)) ℤ,
      ∀ x : A.ComplexPoints ι, ∀ a, e (F.complex ι x) a = ∑ b, M a b • e x b := by
  let _ := A.analyticTopology ι
  let φ := e.toAddMonoidHom.comp ((F.complex ι).comp e.symm.toAddMonoidHom)
  have hc : Continuous φ := he.1.comp ((A.complex_continuous ι F).comp he.2)
  obtain ⟨M, hm⟩ := continuous_torus_matrix circle_character φ hc
  refine ⟨M, fun x a => ?_⟩
  have hφ : φ (e x) = e (F.complex ι x) := by
    change e (F.complex ι (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  exact (congrFun hφ.symm a).trans (hm (e x) a)

/-- Uniqueness on division points makes these matrices a ring action
without changing either the embedding or the uniformisation. -/
private theorem analytic_matrices (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (he : letI := A.analyticTopology ι
          Continuous e ∧ Continuous e.symm) :
    ∃ M : ↥(geometricEndRing A) →+* Matrix (Fin (2 * A.dim)) (Fin (2 * A.dim)) ℤ,
      Function.Injective M ∧ ∀ (f : ↥(geometricEndRing A)) (x : A.Points) a,
        e (A.toComplex ι (f.val x)) a = ∑ b, M f a b • e (A.toComplex ι x) b := by
  have lifts (f : ↥(geometricEndRing A)) :
      ∃ M : Matrix (Fin (2 * A.dim)) (Fin (2 * A.dim)) ℤ, ∀ x : A.Points, ∀ a,
        e (A.toComplex ι (f.val x)) a = ∑ b, M a b • e (A.toComplex ι x) b := by
    obtain ⟨F, hF⟩ := f.property
    obtain ⟨M, hm⟩ := analytic_matrix (A := A) ι e he F
    refine ⟨M, fun x a => ?_⟩
    have h := hm (A.toComplex ι x) a
    rwa [F.complex_toComplex, hF] at h
  choose M hm using lifts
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
      (fun N : Matrix (Fin (2 * A.dim)) (Fin (2 * A.dim)) ℤ =>
        ∑ b, N a b • e (A.toComplex ι x) b) heq).trans (hm g x a).symm)
  exact ⟨{ toFun := M, map_zero' := hzero, map_one' := hone,
           map_add' := hadd, map_mul' := hmul }, hi, hm⟩

private def matrixEnd (n : ℕ) :
    Matrix (Fin n) (Fin n) ℤ →+* Module.End ℤ (Fin n → ℤ) where
  toFun M := Matrix.toLin' M
  map_zero' := map_zero Matrix.toLin'
  map_add' M N := map_add Matrix.toLin' M N
  map_one' := LinearMap.ext fun x => Matrix.one_mulVec x
  map_mul' M N := LinearMap.ext fun x => (Matrix.mulVec_mulVec x M N).symm

variable {g d : ℕ} (i : Member g d)

private structure BettiWitness where
  ρ : MemberOrder i →+* Module.End ℤ (Fin (2 * i.variety.dim) → ℤ)
  faithful : Function.Injective ρ
  T : TorusAction i ρ
  standard : T.basis = LinearEquiv.refl ℤ (Fin (2 * i.variety.dim) → ℤ)
  continuous : letI := i.variety.analyticTopology T.embedding
               Continuous T.torus ∧ Continuous T.torus.symm

private theorem exists_betti (h : AnalyticUniformisation i.variety) :
    Nonempty (BettiWitness i) := by
  obtain ⟨ι, e, he⟩ := h
  obtain ⟨M, hi, hm⟩ := analytic_matrices (A := i.variety) ι e he
  let ρ := (matrixEnd _).comp M
  let b := LinearEquiv.refl ℤ (Fin (2 * i.variety.dim) → ℤ)
  have hj : Function.Injective (matrixEnd (2 * i.variety.dim)) := Matrix.toLin'.injective
  refine ⟨⟨ρ, hj.comp hi, ⟨ι, e, b, ?_⟩, rfl, he⟩⟩
  intro f x a
  have hm' : matrixAction ρ b f = M f := by
    change LinearMap.toMatrix' (Matrix.toLin' (M f)) = M f
    exact LinearMap.toMatrix'_toLin' (M f)
  rw [hm']
  exact hm f x a

variable (h : AnalyticUniformisation i.variety)

def analyticBetti : MemberOrder i →+* Module.End ℤ (Fin (2 * i.variety.dim) → ℤ) :=
  (Classical.choice (exists_betti i h)).ρ

def analyticBettiTorus : TorusAction i (analyticBetti i h) :=
  (Classical.choice (exists_betti i h)).T

theorem analyticBetti_injective : Function.Injective (analyticBetti i h) :=
  (Classical.choice (exists_betti i h)).faithful

theorem analyticBettiTorus_basis :
    (analyticBettiTorus i h).basis = LinearEquiv.refl ℤ (Fin (2 * i.variety.dim) → ℤ) :=
  (Classical.choice (exists_betti i h)).standard

theorem analyticBettiTorus_continuous :
    let T := analyticBettiTorus i h
    letI := i.variety.analyticTopology T.embedding
    Continuous T.torus ∧ Continuous T.torus.symm :=
  (Classical.choice (exists_betti i h)).continuous

/-- Every represented endomorphism acts on the whole complex torus by
the same integral matrix that acts on the algebraic points. -/
theorem analyticBettiTorus_complex (f : MemberOrder i)
    (F : GeometricEndFamily i.variety)
    (hF : F.app (geometricSpec i.K) (𝟙 _) = f.val) :
    let T := analyticBettiTorus i h
    ∀ x : i.variety.ComplexPoints T.embedding, ∀ a,
      T.torus (F.complex T.embedding x) a =
        ∑ b, matrixAction (analyticBetti i h) T.basis f a b • T.torus x b := by
  let T := analyticBettiTorus i h
  obtain ⟨M, hm⟩ := analytic_matrix (A := i.variety) T.embedding T.torus
    (analyticBettiTorus_continuous i h) F
  have heq : M = matrixAction (analyticBetti i h) T.basis f := by
    refine torus_matrix_unique (A := i.variety) T.embedding T.torus f _ _ ?_ (T.action f)
    intro x a
    have ht := hm (i.variety.toComplex T.embedding x) a
    rwa [F.complex_toComplex, hF] at ht
  rw [heq] at hm
  exact hm

end Q473.ModelBridge
