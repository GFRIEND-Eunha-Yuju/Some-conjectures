import PositivePatchSpan
import OAI.NumberTheory.EffectiveVojta.Patch.SimultaneousFractions
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalSections
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta MvPolynomial
namespace Positive
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem local_fraction {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp k} (P : Patch π) [Nonempty P.U] {F : Type} [Field F] [Algebra k F]
    (x : X.pt F) (hx : π.pt x = Sp.pt (algebraMap k F)) (hu : x.support ∈ P.U)
    (f : X.Fn) (hf : f ∈ X.fnLocal x.support) :
    letI := π.spFn.toAlgebra
    ∃ p q : MvPolynomial (Fin P.n) k, aeval (P.ev x) q ≠ 0 ∧
      aeval (P.ev X.ptFn) q * f = aeval (P.ev X.ptFn) p := by
  letI := π.spFn.toAlgebra
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  obtain ⟨p,q,h⟩ := P.exists_fraction_eventually hu (fun _ : Unit => s) (fun _ => hs)
  obtain ⟨hq,he⟩ := h.self_of_nhds
  refine ⟨p (),q,?_,?_⟩
  · rw [← P.eval_ev hx, x.eval_ne_zero_iff]
    exact hq
  · have reg (r : MvPolynomial (Fin P.n) k) : X.RegAt x.support (P.eval r) :=
      P.chart.reg_eval r _ hu
    have eq := congrArg (X.toFn x.support) (he ())
    rw [map_mul, (reg q).toFn, (reg (p ())).toFn] at eq
    rw [← P.eval_ev (x := X.ptFn) π.pt_ptFn_sp q,
      ← P.eval_ev (x := X.ptFn) π.pt_ptFn_sp (p ()), X.eval_ptFn, X.eval_ptFn]
    exact eq

#print axioms local_fraction
end Positive
