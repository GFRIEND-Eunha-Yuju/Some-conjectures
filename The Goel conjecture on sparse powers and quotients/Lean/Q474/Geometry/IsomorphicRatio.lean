import Q474.Geometry.GenericUnits
import Q474.Geometry.SectionRatio

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section

theorem isomorphic_ratio {K : Type} [Field K] {Y : SchFT K} [IsIntegral Y.X] {t : Shape}
    (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (L M : Y.X.Line) (c : Y.X.Fn) (hc : c ≠ 0) :
    L.Isomorphic M ↔ ∃ (d : ℕ) (p q : MvPolynomial (Fin t.n) K),
      0 < d ∧ p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
      Y.X.atGen (polySection g p) ≠ 0 ∧ Y.X.atGen (polySection g q) ≠ 0 ∧
      ∀ x : Y.X, ∃ a : Y.X.Os x, IsUnit a ∧ Y.X.toFn x a =
        (M/L).coeff x * (c * Y.X.atGen (polySection g p) / Y.X.atGen (polySection g q)) := by
  rw [isomorphic_generic_units]
  constructor
  · rintro ⟨f,hf,H⟩
    obtain ⟨d,p,q,hd,hp,hq,qn,e⟩ := generic_ratio_fin g.hom t.enum (f/c)
    change Y.X.atGen (polySection g p) = f / c * Y.X.atGen (polySection g q) at e
    change Y.X.atGen (polySection g q) ≠ 0 at qn
    refine ⟨d,p,q,hd,hp,hq,e.symm ▸ mul_ne_zero (div_ne_zero hf hc) qn,qn,?_⟩
    rw [e,← mul_assoc,mul_div_cancel_right₀ _ qn,mul_div_cancel₀ _ hc]
    exact H
  · rintro ⟨d,p,q,_,_,_,pn,qn,H⟩
    exact ⟨_,div_ne_zero (mul_ne_zero hc pn) qn,H⟩

theorem unit_fraction_iff {R F : Type} [CommRing R] [Field F] (φ : R →+* F)
    (inj : Function.Injective φ) (a b : R) (hb : φ b ≠ 0) (f : F)
    (he : φ a = φ b * f) :
    (∃ u : R, IsUnit u ∧ φ u = f) ↔ Associated b a := by
  constructor
  · rintro ⟨u,hu,hu'⟩
    exact ⟨hu.unit,inj (by change φ (b * u) = φ a; rw [map_mul,hu',he])⟩
  · rintro ⟨u,hu⟩
    refine ⟨u.val,u.isUnit,mul_left_cancel₀ hb ?_⟩
    rw [← map_mul,hu,he]

end
end Q474.Geometry
