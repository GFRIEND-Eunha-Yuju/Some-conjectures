import JacGerm
import JacEvalOs
import JacReduced
import JacTransfer
import JacMinor

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open MvPolynomial

namespace Bridge434.Jac

set_option maxHeartbeats 1800000

variable {k F Ω : Type} [Field k] [Field F] [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] [Algebra k F]
    {X : Scheme.{0}} {π : X ⟶ Sp k}

/-- Excluding a common zero at geometric points excludes it over all
extension fields, with no algebraicity requirement on the latter. -/
theorem patch_transfer {ι : Type} (P : Patch π) (p : ι → MvPolynomial (Fin P.n) k)
    (y : X.pt F) (hy : π.pt y = Sp.pt (algebraMap k F)) (hu : y.support ∈ P.U)
    (hp : ∀ i, aeval (P.ev y) (p i) = 0) :
    ∃ x : X.pt Ω, π.pt x = Sp.pt (algebraMap k Ω) ∧ x.support ∈ P.U ∧
      ∀ i, aeval (P.ev x) (p i) = 0 := by
  have hk : P.ideal ≤ RingHom.ker (aeval (P.ev y)) :=
    (P.ideal_le_ker_iff (P.ev y)).mpr ⟨y, hy, hu, rfl⟩
  let q : (↥P.ideal ⊕ ι) → MvPolynomial (Fin P.n) k := Sum.elim Subtype.val p
  have he : ∀ i, aeval (P.ev y) (q i) = 0 := by
    rintro (a | i)
    · exact hk a.property
    · exact hp i
  obtain ⟨v, hv⟩ := transfer_common_zero Ω q ⟨P.ev y, he⟩
  have hl : P.ideal ≤ RingHom.ker (aeval v) :=
    fun a ha => hv (.inl ⟨a, ha⟩)
  obtain ⟨x, hx, hU, rfl⟩ := (P.ideal_le_ker_iff v).mp hl
  exact ⟨x, hx, hU, fun i => hv (.inr i)⟩

theorem geometric_relations [AlgebraicGeometry.IsReduced X]
    {σ β r : Type} [Fintype r] [DecidableEq r] [DecidableEq σ]
    (P : Patch π) (ρ : σ ≃ Fin P.n) (blocks : List β) (g : β → r → MvPolynomial σ k)
    (hgeo : ∀ x : X.pt Ω, π.pt x = Sp.pt (algebraMap k Ω) → x.support ∈ P.U →
      (∀ l ∈ blocks, ∀ i, aeval (P.ev x ∘ ρ) (g l i) = 0) ∧
      (∃ l ∈ blocks, ∃ a : r → σ, aeval (P.ev x ∘ ρ) (minorPoly (g l) id a) ≠ 0))
    (y : X.pt F) (hy : π.pt y = Sp.pt (algebraMap k F)) (hu : y.support ∈ P.U) :
    letI := (π.spOs y.support).toAlgebra
    let z := fun j => P.z (ρ j) y.support
    let G := fun l => (Matrix.of fun i j => aeval z (pderiv j (g l i))).map y.evalOs
    (∀ l ∈ blocks, ∀ i, aeval z (g l i) = 0) ∧
    (∃ l ∈ blocks, ∃ a : r → σ, ((G l).submatrix id a).det ≠ 0) := by
  letI := (π.spOs y.support).toAlgebra
  intro z G
  constructor
  · intro l hl i
    apply patch_aeval_of_rename_mem P y.support hu ρ
    apply mem_patch_ideal_of_geometric (Ω := Ω)
    intro x hx hU
    rw [aeval_rename]
    exact (hgeo x hx hU).1 l hl i
  · by_contra hn
    let p := fun j : {l // l ∈ blocks} × (r → σ) =>
      rename ρ (minorPoly (g j.1.val) id j.2)
    have hp : ∀ j, aeval (P.ev y) (p j) = 0 := by
      rintro ⟨⟨l, hl⟩, a⟩
      have hz : ((G l).submatrix id a).det = 0 := by
        by_contra h
        exact hn ⟨l, hl, a, h⟩
      unfold p
      rw [aeval_rename, aeval_minorPoly]
      refine Eq.trans ?_ hz
      apply congrArg Matrix.det
      ext i j
      exact (evalOs_aeval y hy z (pderiv (a j) (g l i))).symm
    obtain ⟨x, hx, hU, hzero⟩ := patch_transfer (Ω := Ω) P p y hy hu hp
    obtain ⟨l, hl, a, ha⟩ := (hgeo x hx hU).2
    have h := hzero (⟨l, hl⟩, a)
    unfold p at h
    rw [aeval_rename] at h
    exact ha h

end Bridge434.Jac
