import Q474.Geometry.GenericRatio
import Q474.Geometry.EffStalkDivision
import Q474.Geometry.PolynomialIdeal

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open OAI.NumberTheory.Transcendence.Effective
open ProjectiveTest AGFrame
noncomputable section
variable {K : Type} [Field K] {Y : SchFT K} [IsIntegral Y.X] {t : Shape}
    {L M : Y.X.Line} {s u : Y.X.Raw}

abbrev polySection (g : Y ⟶ target t (base (Sp K))) (p : MvPolynomial (Fin t.n) K) :=
  g.hom.rawMap (PSpace.poly (MvPolynomial.rename t.enum.symm p))

theorem section_ratio_iff (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (hs : L.Reg s) (hu : M.Reg u) (sn : Y.X.atGen s ≠ 0) (un : Y.X.atGen u ≠ 0) :
    Eff (L/M) ↔ ∃ (d : ℕ) (p q : MvPolynomial (Fin t.n) K),
      0 < d ∧ p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
      Y.X.atGen (polySection g p) ≠ 0 ∧ Y.X.atGen (polySection g q) ≠ 0 ∧
      ∀ x : Y.X, u x * polySection g q x ∣ s x * polySection g p x := by
  constructor
  · intro h
    obtain ⟨a,ha,an⟩ := eff_iff_atGen.mp h
    obtain ⟨d,p,q,hd,hp,hq,qn,e⟩ := generic_ratio_fin g.hom t.enum
      (Y.X.atGen a * Y.X.atGen u / Y.X.atGen s)
    refine ⟨d,p,q,hd,hp,hq,?_,qn,?_⟩
    · exact e.symm ▸ mul_ne_zero (div_ne_zero (mul_ne_zero an un) sn) qn
    · apply stalk_division_of_ratio hs hu
        ((PSpace.reg_poly hp.rename_isHomogeneous).pull g.hom)
        ((PSpace.reg_poly hq.rename_isHomogeneous).pull g.hom) ha
      rw [e,mul_right_comm,div_mul_cancel₀ _ sn]
  · rintro ⟨d,p,q,hd,hp,hq,pn,qn,H⟩
    exact eff_of_stalk_division hs hu
      ((PSpace.reg_poly hp.rename_isHomogeneous).pull g.hom)
      ((PSpace.reg_poly hq.rename_isHomogeneous).pull g.hom) sn un pn qn H

end
end Q474.Geometry
