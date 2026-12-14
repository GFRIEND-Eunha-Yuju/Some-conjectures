import Q474.Geometry.TorusGraphLift

/-! Certification that the proposed target coordinates really lie in the
target patch. This step makes specialization valid even for a reducible
input, without assuming that a projection has already been constructed. -/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective AddMonoidAlgebra

namespace Q474.Geometry

noncomputable section

variable {K F α : Type} [Field K] [Field F] [Algebra K F] [Fintype α]
    {X W : Scheme.{0}} {π : X ⟶ Sp K} {P : Patch π} {a : K} {e : EqPatch}

def torusPatchTests {m : ℕ} (s : List (MvPolynomial (Bool × α) K))
    (a : K) (E : List Poly) (u : Fin m → MvPolynomial (Bool × α) K) : Prop :=
  ∀ p ∈ E, MvPolynomial.aeval u (p.val a m) ∈ torusNodeIdeal s

theorem effective_torus_patch_tests :
    Can (ALL (α K : Type) [Fintype α] [Field K] [CharZero K] [ERep α] [ERep K],
      enumField K ⟶ₑ finData α ⟶ₑ
      INPUT (s : List (MvPolynomial (Bool × α) K)) (m : ℕ)
        (a : K) (E : List Poly) (u : Fin m → MvPolynomial (Bool × α) K),
        getE (torusPatchTests s a E u)) := by
  eff_intro α K _ _ _ _ _ field data s m a E u
  eff_obtain l hl := data eff_snd
  eff_have : INPUT r, getE (r ∈ torusNodeIdeal s)
  · eff_intro r
    rw [torusNodeIdeal, Ideal.mem_comap]
    eff_apply effective_torus_node_mem α K s l r hl <;> eff
  unfold torusPatchTests
  eff [effective_graph_polynomial]

theorem torus_patch_test_generic [IsIntegral W]
    (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)))
    (s : List (MvPolynomial (Bool × α) K))
    (hi : RingHom.ker i.spFn = nodeRadical (torusPresentation K α) s)
    (he : e.Encodes a P) (u : Fin P.n → MvPolynomial (Bool × α) K) :
    letI := (i ≫ Sp.map (singleZeroRingHom (R := K) (M := α → ℤ))).spFn.toAlgebra
    ∀ (x : X.pt W.Fn), π.pt x = Sp.pt (algebraMap K W.Fn) → x.support ∈ P.U →
      P.ev x = (fun j => i.spFn (torusPresentation K α (u j))) →
      torusPatchTests s a e.2 u := by
  letI := (i ≫ Sp.map (singleZeroRingHom (R := K) (M := α → ℤ))).spFn.toAlgebra
  intro x hx hP hc p hp
  let η := presentedEvaluation i.spFn (fun c => (i.spFn_comp_map singleZeroRingHom c).symm)
  have hk : torusNodeIdeal s = RingHom.ker η := by
    rw [torusNodeIdeal, ← hi]
    rfl
  have hz := ((he.2 (P.coord x)).mpr ⟨x, hx, hP, rfl⟩).2 p hp
  rw [Patch.coord, hc, Poly.eval_ofFn] at hz
  rw [hk, RingHom.mem_ker, MvPolynomial.comp_aeval_apply]
  exact hz

theorem torus_patch_test_lift (s : List (MvPolynomial (Bool × α) K))
    (he : e.Encodes a P) (u : Fin P.n → MvPolynomial (Bool × α) K)
    (ht : torusPatchTests s a e.2 u)
    (z : ℕ → AddMonoidAlgebra K (α → ℤ) →+* F) (m : ℕ)
    (hz : ∀ c, z m (single 0 c) = algebraMap K F c)
    (hm : nodeHit (torusPresentation K α) z s m) :
    ∃ x : X.pt F, π.pt x = Sp.pt (algebraMap K F) ∧ x.support ∈ P.U ∧
      P.ev x = fun j => z m (torusPresentation K α (u j)) := by
  let η := presentedEvaluation (z m) hz
  have hh : e.Holds (algebraMap K F a) (List.ofFn fun j => η (u j)) := by
    refine ⟨List.length_ofFn.trans he.1.symm, ?_⟩
    intro p hp
    rw [Poly.eval_ofFn, ← MvPolynomial.comp_aeval_apply]
    exact hm.radical (Ideal.mem_comap.mp (ht p hp))
  obtain ⟨x, hx, hP, hc⟩ := (he.2 _).mp hh
  exact ⟨x, hx, hP, List.ofFn_injective hc⟩

end
end Q474.Geometry
