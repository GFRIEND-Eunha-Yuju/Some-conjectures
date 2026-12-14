import Q474.PolynomialTuple
import Q474.Geometry.StandardGraph

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section

variable {K : Type} [Field K] {Y : SchFT K} {t s : Shape}
    (g : Y ⟶ target t (base (Sp K))) (f : Y ⟶ target s (base (Sp K)))
    (j : Fin t.n) (w : Fin s.n → MvPolynomial (Fin t.n) K)

def tupleAt (i : Fin s.n) : Prop :=
  EveryAC K fun _ _ _ ρ =>
    ∀ (x : Y.pt (Sp.pt ρ)) (z : (standardAP K t j).obj.pt (Sp.pt ρ))
      (y : (standardAP K s i).obj.pt (Sp.pt ρ)),
      g.pt x = (standardMap K t j).pt z → f.pt x = (standardMap K s i).pt y →
      IsUnit ((w i).eval₂ ρ ((standardAP K t j).atPt z.val)) ∧
      ∀ k, (w k).eval₂ ρ ((standardAP K t j).atPt z.val) =
        (w i).eval₂ ρ ((standardAP K t j).atPt z.val) * (standardAP K s i).atPt y.val k

theorem tupleAt_field (i : Fin s.n) (h : tupleAt g f j w i)
    {F : Type} [Field F] (ρ : K →+* F) (x : Y.X.pt F) (hx : Y.π.pt x = Sp.pt ρ)
    (z : (standardAP K t j).obj.X.pt F) (y : (standardAP K s i).obj.X.pt F)
    (hz : g.hom.pt x = (standardMap K t j).hom.pt z)
    (hy : f.hom.pt x = (standardMap K s i).hom.pt y) :
    IsUnit ((w i).eval₂ ρ ((standardAP K t j).atPt z)) ∧
      ∀ k, (w k).eval₂ ρ ((standardAP K t j).atPt z) =
        (w i).eval₂ ρ ((standardAP K t j).atPt z) * (standardAP K s i).atPt y k := by
  let σ := algebraMap F (AlgebraicClosure F)
  have hz' : (standardAP K t j).obj.π.pt z = Sp.pt ρ := by
    rw [← (standardMap K t j).pt_over,← hz,g.pt_over,hx]
  have hy' : (standardAP K s i).obj.π.pt y = Sp.pt ρ := by
    rw [← (standardMap K s i).pt_over,← hy,f.pt_over,hx]
  have hm := h (σ.comp ρ)
    ⟨x.map σ,by rw [Scheme.pt.pt_map,hx,Sp.pt_map]⟩
    ⟨z.map σ,by rw [Scheme.pt.pt_map,hz',Sp.pt_map]⟩
    ⟨y.map σ,by rw [Scheme.pt.pt_map,hy',Sp.pt_map]⟩
    (by
      apply Subtype.ext
      change g.hom.pt (x.map σ) = (standardMap K t j).hom.pt (z.map σ)
      rw [Scheme.pt.pt_map,Scheme.pt.pt_map,hz])
    (by
      apply Subtype.ext
      change f.hom.pt (x.map σ) = (standardMap K s i).hom.pt (y.map σ)
      rw [Scheme.pt.pt_map,Scheme.pt.pt_map,hy])
  simp only [AP.atPt_map,← MvPolynomial.eval₂_comp_left,Function.comp_apply] at hm
  refine ⟨isUnit_iff_ne_zero.mpr (fun e => hm.1.ne_zero (by rw [e,map_zero])),fun k => ?_⟩
  apply σ.injective
  rw [map_mul]
  exact hm.2 k

theorem tuple_scale_iff {F : Type} [Field F] (x : Y.X.pt F)
    (i : Fin s.n) (b v : Fin s.n → F) (hi : b i = 1)
    (hb : PSpace.Rep ((f.hom ≫ prod.snd).pt x) (b ∘ s.enum)) :
    (∃ u : Fˣ, ∀ k, v k = u.val * x.eval ((f.hom ≫ prod.snd).rawMap
      (PSpace.X (s.enum.symm k)))) ↔ IsUnit (v i) ∧ ∀ k, v k = v i * b k := by
  obtain ⟨a,ha⟩ := hb.exists_unit_smul ((PSpace.hasCoords_pull_X _).rep x)
  have he (k : Fin s.n) : x.eval ((f.hom ≫ prod.snd).rawMap (PSpace.X (s.enum.symm k))) =
      a.val * b k := by
    have e := congrFun ha (s.enum.symm k)
    change a.val * b (s.enum (s.enum.symm k)) = _ at e
    rw [Equiv.apply_symm_apply] at e
    exact e.symm
  constructor
  · rintro ⟨u,h⟩
    constructor
    · rw [h i,he,hi,mul_one]
      exact u.isUnit.mul a.isUnit
    · intro k
      rw [h k,h i,he,he,hi,mul_one,mul_assoc]
  · rintro ⟨h,hv⟩
    refine ⟨h.unit * a⁻¹,fun k => ?_⟩
    rw [hv k,he,Units.val_mul,IsUnit.unit_spec,Units.val_inv_eq_inv_val,
      mul_assoc,← mul_assoc (a.val⁻¹),inv_mul_cancel₀ a.ne_zero,one_mul]

end
end Q474.Geometry
