import Q474.Geometry.TorusGraphTests
import Q474.Geometry.GraphData
import Q474.Geometry.StratumFractions

/-! Generic completeness and pointwise soundness of the polynomial graph
test. The latter only uses a point satisfying the original list of equations. -/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open AddMonoidAlgebra Polynomial

namespace Q474.Geometry

noncomputable section

variable {K F α : Type} [Field K] [Field F] [Algebra K F] [Fintype α]
    {X Y W : Scheme.{0}} {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {P : Patch π} {Q : Patch ρ} {f : Y ⟶ X} {a : K} {E : List Poly}

def presentedEvaluation (z : AddMonoidAlgebra K (α → ℤ) →+* F)
    (hz : ∀ c, z (single 0 c) = algebraMap K F c) :
    MvPolynomial (Bool × α) K →ₐ[K] F :=
  { z.comp (torusPresentation K α) with
    commutes' := by
      intro c
      change z (torusPresentation K α (MvPolynomial.C c)) = _
      rw [torusPresentation_C, hz] }

theorem torus_graphTests_exists [IsIntegral W]
    (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ))) [IsClosedImmersion i]
    (s : List (MvPolynomial (Bool × α) K))
    (hi : RingHom.ker i.spFn = nodeRadical (torusPresentation K α) s)
    (hf : f ≫ π = ρ) (h : GraphEqs P Q f a E) (cut : Poly)
    (u : Fin P.n → MvPolynomial (Bool × α) K) :
    letI := (i ≫ Sp.map (singleZeroRingHom (R := K) (M := α → ℤ))).spFn.toAlgebra
    ∀ (x : X.pt W.Fn), π.pt x = Sp.pt (algebraMap K W.Fn) → x.support ∈ P.U →
      P.ev x = (fun j => i.spFn (torusPresentation K α (u j))) →
      ∀ y : Y.pt W.Fn, f.pt y = x → y.support ∈ Q.outside a cut →
      ∃ d, ∃ v : Fin Q.n → Polynomial (MvPolynomial (Bool × α) K), ∃ inverse,
        graphTests a E cut (torusNodeIdeal s) d u v inverse := by
  letI := (i ≫ Sp.map (singleZeroRingHom (R := K) (M := α → ℤ))).spFn.toAlgebra
  intro x hx hP hc y hxy hy
  let η := presentedEvaluation i.spFn (fun c => (i.spFn_comp_map singleZeroRingHom c).symm)
  have hη (t : W.Fn) : ∃ b d, η d ≠ 0 ∧ η b = t * η d := by
    obtain ⟨b, d, hd, he⟩ := stratum_fractions i t
    obtain ⟨b, rfl⟩ := torusPresentation_surjective K α b
    obtain ⟨d, rfl⟩ := torusPresentation_surjective K α d
    exact ⟨b, d, hd, he⟩
  have hk : torusNodeIdeal s = RingHom.ker η := by
    rw [torusNodeIdeal, ← hi]
    rfl
  obtain ⟨d, hd, v, inverse, he, hinv⟩ :=
    graph_data_on_open hf h cut η hη u x hx hP hc y hxy hy
  rw [hk]
  exact ⟨d, v, inverse, fun hzero => hd (RingHom.mem_ker.mp hzero), he, hinv⟩

theorem torus_graphTests_lift (s : List (MvPolynomial (Bool × α) K))
    (hf : f ≫ π = ρ) (h : GraphEqs P Q f a E) (cut : Poly)
    (d : MvPolynomial (Bool × α) K)
    (u : Fin P.n → MvPolynomial (Bool × α) K)
    (v : Fin Q.n → Polynomial (MvPolynomial (Bool × α) K))
    (inverse : Polynomial (MvPolynomial (Bool × α) K))
    (ht : graphTests a E cut (torusNodeIdeal s) d u v inverse)
    (z : ℕ → AddMonoidAlgebra K (α → ℤ) →+* F) (m : ℕ)
    (hz : ∀ c, z m (single 0 c) = algebraMap K F c)
    (hm : nodeHit (torusPresentation K α) z s m) (hd : z m (torusPresentation K α d) ≠ 0)
    (x : X.pt F) (hx : π.pt x = Sp.pt (algebraMap K F)) (hP : x.support ∈ P.U)
    (hc : P.ev x = fun j => z m (torusPresentation K α (u j))) :
    ∃ y : Y.pt F, f.pt y = x ∧ y.support ∈ Q.outside a cut := by
  refine graph_lift_on_open hf h cut (torusNodeIdeal s) d (fun j => C (u j)) v inverse
    ht.2.1 ht.2.2 (presentedEvaluation (z m) hz) ?_ hd x hx hP ?_
  · intro r hr
    exact RingHom.mem_ker.mpr (hm.radical (Ideal.mem_comap.mp hr))
  · simp only [Patch.coord, hc, aevalTower_C]
    rfl

end
end Q474.Geometry
