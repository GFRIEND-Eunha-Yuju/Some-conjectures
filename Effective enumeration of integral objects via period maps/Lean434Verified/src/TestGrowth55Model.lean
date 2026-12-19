import TestGrowth55Top
import TestLinearPart55
import TestValDescent55

/-! A complete linear system can be approximated on one smooth projective
    model. The effective comparison, the full section count, and the top
    intersection estimate all concern the same moving part. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Positive.Active.Deng.Higher52
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 7400
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsProjective.isProper
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {D : ℕ}

private theorem trdeg_dim {K : Type} [Field K] (π : X ⟶ Sp K) [IsProper π] :
    let := π.spFn.toAlgebra; Algebra.trdeg K X.Fn = Volume.dim X := by
  let := π.spFn.toAlgebra
  let x := genericPoint X
  let r : X.Fn →+* X.residueField x := IsLocalRing.residue (X.Os x)
  have h : (Volume.dim X : ℕ∞) = Order.height x := by
    exact_mod_cast (Volume.coe_dim π).trans (Scheme.dim_eq_height (x := x)
      (fun _ ↦ (genericPoint_spec X).specializes trivial))
  have eq : X.ptRes x = X.ptFn.map r := rfl
  rw [π.height_eq_trdeg,eq,Scheme.pt.pt_map,π.pt_ptFn_sp,
    Sp.pt_map,Sp.toRingHom_pt,RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (residue_surjective (R := X.Os x)),add_zero] at h
  exact Cardinal.toENat_eq_natCast.mp h.symm

theorem dim_birat {K : Type} [Field K] (π : X ⟶ Sp K) [IsProper π] {f : Y ⟶ X}
    [IsProper (f ≫ π)] (hf : Birat f) : Volume.dim Y = Volume.dim X := by
  let := π.spFn.toAlgebra
  let := (f ≫ π).spFn.toAlgebra
  have := hf.isDominant
  let u : X.Fn →ₐ[K] Y.Fn := { f.mapFn with commutes' := fun c ↦ (f.spFn_comp π c).symm }
  let e := AlgEquiv.ofBijective u hf.bijective_mapFn
  exact_mod_cast (trdeg_dim (f ≫ π)).symm.trans (e.trdeg_eq.symm.trans (trdeg_dim π))

theorem pure_dim (π : X ⟶ Sp ℂ) [IsProper π] [Smooth π] (h : Volume.dim X = D) :
    Numerical.Pure π D := by
  obtain ⟨d,hd⟩ := Numerical.exists_pure π
  have e : Volume.dim X = d := by exact_mod_cast (Volume.coe_dim π).trans hd.dim
  rwa [← h, e]

variable (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π]

omit [IsProjective π] in
theorem hd_birat {f : Y ⟶ X} [IsProper f] (hf : Birat f) (L : X.Line) :
    hd (f ≫ π) (f.lineMap L) = hd π L := by
  rw [hd_eq,hd_eq,h0_birat π hf]

omit [Smooth π] in
theorem hd_le_of_eff {B M : X.Line} (h : Eff (B/M)) : hd π M ≤ hd π B := by
  simpa only [mul_div_cancel] using hd_le_mul π h M

/-- The error line is pulled back from X with an exponent chosen before L.
    No flag, positivity of L, or choice of model is assumed. -/
theorem approximation {Q : X.Line} (hq : Big Q) (gq : Q.GloballyGenerated)
    (hD : Volume.dim X = D) :
    ∃ r : ℕ, 0 < r ∧ ∀ L : X.Line, Eff L →
      ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (_ : IsIntegral Y) (B : Y.Line),
        Smooth (f ≫ π) ∧ IsProjective (f ≫ π) ∧ IsProjective f ∧ Birat f ∧
        Numerical.Pure (f ≫ π) D ∧ B.GloballyGenerated ∧ Eff (f.lineMap (L * Q^r) / B) ∧
        (D.factorial:ℤ)*hd π L ≤ selfCut (f ≫ π) D B := by
  subst D
  obtain ⟨r,hr,h⟩ := uniform_top π hq gq
  refine ⟨r,hr,?_⟩
  intro L he
  obtain ⟨Y,f,hy,M,sm,py,pf,_,hf,_,hm,ef,le⟩ := LinearPart55.linear_part π he
  have hp := pure_dim (f ≫ π) (dim_birat π hf)
  refine ⟨Y,f,hy,M * f.lineMap (Q^r),sm,py,pf,hf,hp,hm.mul ((gq.pow r).pull f),?_,?_⟩
  · rwa [map_mul,mul_div_mul_right_eq_div]
  · have hl : hd π L ≤ hd (f ≫ π) M := by rw [hd_eq,hd_eq]; exact_mod_cast le
    exact (mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg _)).trans (h f hf hp M hm)

#print axioms dim_birat
#print axioms pure_dim
#print axioms hd_birat
#print axioms hd_le_of_eff
#print axioms approximation
end Positive.Active.Deng.Growth55
