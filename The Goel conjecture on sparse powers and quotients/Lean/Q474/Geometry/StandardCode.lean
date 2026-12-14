import Q474.Geometry.StandardAP

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

@[local effect] theorem standardAP_data :
    Can (EFIELD K, INPUT (s : Shape) (j : Fin s.n), getE (standardAP K s j)) := by
  eff_intro' K s j
  eff_rep
  eff_change getE s.n ∧ₑ getE (⟨[MvPolynomial.X j - 1]⟩ : Eqns K (Fin s.n))
  eff_split
  · eff
  · eff_rep
    eff_change getE ([MvPolynomial.X j - 1] : List (MvPolynomial (Fin s.n) K))
    eff

set_option maxHeartbeats 1300000 in
theorem standardMap_data :
    Can (EFIELD K, INPUT (s : Shape) (j : Fin s.n), getE (standardMap K s j)) := by
  eff_intro' K s j
  eff_aux eff_apply introHom
  eff_intro' A ρ G x hx
  eff_apply introNames
  eff_intro b _
  let a : Fin s.n → A := (standardAP K s j).atPt x
  eff_kvia ∃ w : Fin s.n → A, names w x ∧ agree s w (b ∘ Fin.natAdd (arity (base (Sp K))))
  · unfold agree
    eff
  · have ha : names (Fin.append (fun _ : Fin (arity (base (Sp K))) => (0 : A)) a)
        ((standardMap K s j).hom.pt x) := by
      refine ⟨trivial,?_⟩
      erw [append_comp_right]
      exact (rep_iff ..).mpr ⟨standard_rep K s j x,j,
        (standard_solves K s j ..).mp ((standardAP K s j).atPt_solves x)⟩
    let y := (standardMap K s j).pt ⟨x,hx⟩
    change (∃ w : Fin s.n → A, w = a ∧ agree s w _) ↔ names b y.1
    rw [exists_eq_left]
    refine Iff.trans ?_ (shares_iff_of_names (x := y) ha)
    rw [shares_iff]
    erw [append_comp_right]
    exact (and_iff_right ⟨(proj s (base (Sp K))).pt y,trivial,trivial⟩).symm

end
end Q474.Geometry
