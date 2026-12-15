import PositiveProjectedAffine
import OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
namespace Positive
noncomputable section
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

theorem projected_patch {F I : Type} [Field F] [Finite I] {X : Scheme.{0}}
    {π : X ⟶ Sp F} (c : AChart π) (v : I → X.Raw) (hv : ∀ i, X.RegOn c.U (v i)) :
    ∃ P : Projected F I, ∀ x, P.Holds (RingHom.id _) x ↔
      ∃ y : X.pt F, π.pt y = Sp.pt (RingHom.id F) ∧ y.support ∈ c.U ∧
        ∀ i, y.eval (v i) = x i := by
  classical
  letI : Algebra F Γ(X, c.U) := (scalar π c.U).toAlgebra
  let z := fun i => (c.reg i).sectionOf
  have hz : ∀ i, Corr (c.z i) (z i) := fun i => (c.reg i).germOs_sectionOf
  let q : MvPolynomial c.I F →ₐ[F] Γ(X, c.U) := aeval z
  have hq : Function.Surjective q := (corr_gen π hz).mp c.gen
  have eq (p : MvPolynomial c.I F) : Corr (c.eval p) (q p) := corr_poly π hz p
  letI : Algebra.FiniteType F Γ(X, c.U) := Algebra.FiniteType.of_surjective q hq
  let a := fun i => (hv i).sectionOf
  have ha : ∀ i, Corr (v i) (a i) := fun i => (hv i).germOs_sectionOf
  obtain ⟨P,hP⟩ := projected_affine (F := F) a
  refine ⟨P, fun x => (hP x).trans ?_⟩
  constructor
  · rintro ⟨φ,hφ⟩
    let y := c.aff.genericPt.map φ.toRingHom
    have read {w : X.Raw} {b : Γ(X, c.U)} (h : Corr w b) :
        y.eval w = φ b := by
      have r : c.aff.genericPt.Reads w b := by
        refine (c.aff.generic_reads _).congr fun t => ?_
        rw [X.rawOf_apply _ (c.aff.generic_mem t), h]
      exact (r.map φ.toRingHom).eval
    have base : (π.pt y).toRingHom = RingHom.id F := by
      apply RingHom.ext
      intro t
      have e : eval₂ (π.pt y).toRingHom (c.ev y) (C t) = φ (q (C t)) :=
        (c.eval_ev y (C t)).symm.trans (read (eq (C t)))
      simpa [q] using e
    refine ⟨y, ?_, c.aff.generic_mem _, fun i => (read (ha i)).trans (hφ i)⟩
    rw [← base, Sp.pt_toRingHom]
  · rintro ⟨y,hy,hu,hx⟩
    let e : MvPolynomial c.I F →ₐ[F] F := aeval (c.ev y)
    have ev (p : MvPolynomial c.I F) : y.eval (c.eval p) = e p := by
      rw [c.eval_ev, hy, Sp.toRingHom_pt]
      rfl
    have hk : RingHom.ker q.toRingHom ≤ RingHom.ker e.toRingHom := by
      intro p hp
      have zero : q p = 0 := hp
      change e p = 0
      rw [← ev, Scheme.pt.eval_def, ← eq p _ hu, zero, map_zero, map_zero]
    refine ⟨AlgHom.liftOfSurjective q hq e hk, fun i => ?_⟩
    obtain ⟨p,hp⟩ := hq (a i)
    rw [← hp, AlgHom.liftOfSurjective_apply, ← ev, ← hx i,
      Scheme.pt.eval_def, Scheme.pt.eval_def, ← eq p _ hu, hp, ha i _ hu]

end
end Positive
