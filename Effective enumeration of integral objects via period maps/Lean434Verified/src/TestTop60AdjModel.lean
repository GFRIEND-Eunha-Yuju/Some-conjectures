import TestTop60AdjExterior
import TestPower60AmbientWedge
import TestPower60BranchSelected

/-! Closed adjunction with the actual order sheaf and the actual line in
`StratumLoss`. No projectivity is used, and Z need not be integral. -/
noncomputable section
namespace Q478.Top60.Adj
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Principal58 Q478.Fraction60 Q478.Power60
open scoped ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

variable {W : ComplexVariety} {S : Finset (PrimeDivisor W.scheme)} {w : Finset ↥S}
    {d : ℕ} {ω : RationalTopForms W d} {K : WeilDivisor W.scheme}
    {Z : Scheme.{0}} {i : Z ⟶ W.scheme} [IsClosedImmersion i]
    {G : W.scheme.Line} {c : Frames W}

/-- The order module for the *sum* restricts to the ordinary exterior power
on the scheme-theoretic intersection. The two Cartier models are constructed
on W; no divisor theory on Z and no flatness of the immersion are needed. -/
theorem divisor_adjunction (hn : W.IsNormal) (hd : topologicalKrullDim W.scheme = d)
    (hK : IsDivisorOfForm W d ω K) (snc : W.structural.SNC (centres S))
    (hk : i.ker = multiIdeal (centres S) (w : Set ↥S)) :
    Nonempty ((i.map𝒪.pullMod (divMod W hn (K + primeSum w))).Equiv
      ((cotangent.family (i ≫ W.structural)).diff.omega.exterior (d - w.card))) := by
  have : Smooth W.structural := snc.smooth
  have rank (z : Z) : W.structural.rdim (i z) = d :=
    Nat.cast_injective (R := WithBot ℕ∞) ((W.structural.rdim_eq_dim (i z)).trans hd)
  obtain ⟨_,ck⟩ := charts_of_equations (smooth_equation W K)
  obtain ⟨H,hH⟩ := ck.model hn
  obtain ⟨_,cw⟩ := charts_of_equations (smooth_equation W (primeSum w))
  obtain ⟨D,hD⟩ := cw.model hn
  obtain ⟨a,ha,cut⟩ := selected_cut hn snc hD
  obtain ⟨b⟩ := ambient_wedge hd hK hH
  have model := hD.mul hH hn
  rw [add_comm (primeSum w) K] at model
  obtain ⟨m⟩ := model.equiv hn
  obtain ⟨e⟩ := exterior_finset W.structural i snc w hk rank ha cut.stalk
  exact ⟨(pull_equiv i (m.symm.trans (b.twist D))).trans e⟩

/-- No new choice of the adjoint line: this works for the supplied G and
its original system of rational frames. -/
theorem model_adjunction (hd : topologicalKrullDim W.scheme = d)
    (hK : IsDivisorOfForm W d ω K) (snc : W.structural.SNC (centres S))
    (hk : i.ker = multiIdeal (centres S) (w : Set ↥S)) (hG : Models W (K + primeSum w) c G) :
    Nonempty ((i.lineMap G).toMod.Equiv
      ((cotangent.family (i ≫ W.structural)).diff.omega.exterior (d - w.card))) := by
  have : Smooth W.structural := snc.smooth
  have hn : W.IsNormal := OAI.NumberTheory.Vojta.Geometry.normal_of_smooth W.structural
  obtain ⟨e⟩ := restrict_model hn i hG
  obtain ⟨b⟩ := divisor_adjunction hn hd hK snc (w := w) hk
  exact ⟨e.trans b⟩

/-- Keep the same twist and the same nonzero class in any cohomological
degree, without replacing the stratum by its irreducible components. -/
theorem transport (hd : topologicalKrullDim W.scheme = d)
    (hK : IsDivisorOfForm W d ω K) (snc : W.structural.SNC (centres S))
    (hk : i.ker = multiIdeal (centres S) (w : Set ↥S)) (hG : Models W (K + primeSum w) c G)
    {V : Z.Line} {q : ℤ} (y : (i.lineMap G * V).toMod.H q) (hy : y ≠ 0) :
    ∃ e : (i.lineMap G * V).toMod.Equiv
      (((cotangent.family (i ≫ W.structural)).diff.omega.exterior (d - w.card)).twist V),
      e.toHom.H q y ≠ 0 := by
  obtain ⟨b⟩ := model_adjunction hd hK snc (w := w) hk hG
  have eq : Nonempty ((i.lineMap G * V).toMod.Equiv
      (((cotangent.family (i ≫ W.structural)).diff.omega.exterior (d - w.card)).twist V)) := by
    rw [mul_comm]; exact ⟨b.twist V⟩
  obtain ⟨e⟩ := eq
  exact ⟨e,fun h ↦ hy ((e.toHom.bijective_H (fun z ↦ (e z).bijective) q).injective
    (h.trans (map_zero _).symm))⟩

end Q478.Top60.Adj
