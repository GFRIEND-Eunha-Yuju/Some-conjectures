import Q473.HeightBridge.Residue
import Q473.HeightBridge.HomogeneousFraction

namespace Q473.Height

/-- Obtain homogeneous presentations from the coordinate ring of an affine chart. -/
theorem projective_presentations
    {P D F k X : Type} [Field F] [Field k]
    [TopologicalSpace X] [IrreducibleSpace X]
    (affine : Type) [CommRing affine] [Algebra k affine]
    [Algebra affine F] [IsFractionRing affine F]
    (x : P → D → k) (R : P → Subring F) (φ : ∀ p, R p →+* k)
    (point : P → X) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (i₀ : D) (chart : ∀ p, point p ∈ U → x p i₀ ≠ 0)
    (generators : D → affine)
    (generate : Algebra.adjoin k (Set.range generators) = ⊤)
    (spec : ∀ p, point p ∈ U → affine →ₐ[k] k)
    (heval : ∀ p hp a, algebraMap affine F a ∈ R p ∧
      residueEval R φ (algebraMap affine F a) p = spec p hp a)
    (chart_eval : ∀ p hp j, spec p hp (generators j) = x p j / x p i₀)
    (domain : ∀ z : F, ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ ∀ p, point p ∈ O → z ∈ R p) :
    ∃ bad : F → Set X, (∀ z, IsClosed (bad z)) ∧ (∀ z, bad z ≠ Set.univ) ∧
      (∀ z p, point p ∉ bad z → z ∈ R p) ∧
      ∀ z, HasHomogeneousPresentation x (residueEval R φ z) (fun p => point p ∉ bad z) := by
  classical
  have fraction (z : F) : ∃ a b : affine, algebraMap affine F b ≠ 0 ∧
      algebraMap affine F a / algebraMap affine F b = z := by
    by_cases hz : z = 0
    · exact ⟨0, 1, by simp, by simp [hz]⟩
    obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective affine z
    refine ⟨a,b,?_,hab⟩
    intro h
    rw [h, div_zero] at hab
    exact hz hab.symm
  have stage (z : F) : ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
      (∀ p, point p ∉ Z → z ∈ R p) ∧
      HasHomogeneousPresentation x (residueEval R φ z) (fun p => point p ∉ Z) := by
    obtain ⟨a,b,hb,rfl⟩ := fraction z
    obtain ⟨O, ho, hneO, hinv⟩ := domain ((algebraMap affine F b)⁻¹)
    let good (p : P) := point p ∉ (U ∩ O)ᶜ
    have mem (p : P) (hp : good p) : point p ∈ U ∩ O := not_not.mp hp
    have hx (p : P) (hp : good p) := chart p (mem p hp).1
    have forms (t : affine) :
        HasChartPresentation x i₀ good (residueEval R φ (algebraMap affine F t)) := by
      apply hasChartPresentation_of_restrict_mem_adjoin x i₀ good hx
      let eval : affine →ₐ[k] ({p // good p} → k) := {
        toFun := fun y p => spec p.val (mem p.val p.property).1 y
        map_zero' := by ext p; exact map_zero _
        map_one' := by ext p; exact map_one _
        map_add' := by intro y z; ext p; exact map_add _ _ _
        map_mul' := by intro y z; ext p; exact map_mul _ _ _
        commutes' := by intro c; ext p; exact AlgHom.commutes _ _ }
      let alg := Algebra.adjoin k (Set.range (fun j : D =>
        fun p : {p // good p} => x p.val j / x p.val i₀))
      have hle : Algebra.adjoin k (Set.range generators) ≤ alg.comap eval := by
        apply Algebra.adjoin_le
        rintro _ ⟨j,rfl⟩
        change eval (generators j) ∈ alg
        exact Algebra.subset_adjoin ⟨j, funext fun p =>
          (chart_eval p.val (mem p.val p.property).1 j).symm⟩
      rw [generate] at hle
      have heq : (fun p : {p // good p} => residueEval R φ (algebraMap affine F t) p.val)
          = eval t := funext fun p => (heval p.val (mem p.val p.property).1 t).2
      rw [heq]
      exact hle (show t ∈ (⊤ : Subalgebra k affine) from trivial)
    refine ⟨(U ∩ O)ᶜ, (hU.inter ho).isClosed_compl, ?_, ?_, ?_⟩
    · intro he
      obtain ⟨q,hq⟩ := nonempty_preirreducible_inter hU ho hne hneO
      exact (show q ∈ (U ∩ O)ᶜ by rw [he]; trivial) hq
    · intro p hp
      have h := mem p hp
      rw [div_eq_mul_inv]
      exact (R p).mul_mem (heval p h.1 a).1 (hinv p h.2)
    · refine (forms a).fraction (forms b) hx ?_ ?_
      · intro p hp
        have h := mem p hp
        exact residueEval_ne_zero R φ hb (heval p h.1 b).1 (hinv p h.2)
      · intro p hp
        have h := mem p hp
        simpa only [pow_one] using residueEval_div_pow R φ (heval p h.1 a).1
          (heval p h.1 b).1 hb (hinv p h.2) 1
  choose bad hclosed hproper hmem hform using stage
  exact ⟨bad, hclosed, hproper, hmem, hform⟩

end Q473.Height
