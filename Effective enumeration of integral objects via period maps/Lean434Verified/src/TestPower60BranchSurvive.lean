import TestTop60AdjModel
import TestPower60BranchProgram
import TestPower60BranchRootCover
import TestPower60TorsionCover

/-! # Nonvanishing on a projective smooth scheme, in line coordinates

We keep a model of the ordinary top exterior power as a line bundle. This
allows every ramification step to be treated by a trace on a single line.
Neither purity nor a preferred frame on a connected component is assumed
when defining the cohomological obstruction. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry Q478.Top60 Positive.TheoremSix.Descent56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 710000
attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god

variable {X Y : Scheme.{0}} {f : X ⟶ Sp ℂ} {p : Y ⟶ X} {d : ℕ} {j : ℤ}
    {U K V : X.Line} {B : Y.Line}

abbrev TopExterior (f : X ⟶ Sp ℂ) (d : ℕ) :=
  (cotangent.family f).diff.omega.exterior d

def Survives (f : X ⟶ Sp ℂ) (d : ℕ) (j : ℤ) (U : X.Line) : Prop :=
  ∃ K : X.Line, Nonempty (K.toMod.Equiv (TopExterior f d)) ∧
    ∃ y : (K * U).toMod.H j, y ≠ 0

def ExteriorLoss : Prop := ∃ (X : Scheme.{0}) (f : X ⟶ Sp ℂ) (_ : IsProjective f)
    (d : ℕ) (j : ℤ) (U : X.Line) (ι : Type) (_ : Fintype ι)
    (D : ι → X.IdealSheafData) (m : ℕ) (b : ι → ℕ) (a : X.Raw),
    (∀ x, f.rdim x = d) ∧ 0 < j ∧ Branch f U m D b a ∧ Survives f d j U

theorem CanonicalLoss.exterior (loss : CanonicalLoss) : ExteriorLoss := by
  obtain ⟨W,sm,d,hd,ω,K,hK,S,w,_,snc,Z,i,ci,ker,pr,_,_,G,c,hG,V,ι,fi,D,m,b,a,h,j,hj,_,_,y,hy⟩ := loss
  have e := Adj.model_adjunction hd hK snc (w := w) ker hG
  exact ⟨Z,i ≫ W.structural,pr,d-w.card,j,V,ι,fi,D,m,b,a,rdim_closed hd snc w ker,
    by exact_mod_cast hj,h,i.lineMap G,e,y,hy⟩

theorem exterior_of_projective (bad : ProjectiveObstruction) : ExteriorLoss := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,b⟩ := bad
  exact b.canonical.exterior

lemma Survives.iso (h : Survives f d j U) (e : U.Isomorphic V) : Survives f d j V := by
  obtain ⟨K,hK,y,hy⟩ := h
  obtain ⟨b⟩ := LineBundle.isomorphic_iff_equiv.mp e
  let u : (K * U).toMod.Equiv (K * V).toMod := b.twist K
  exact ⟨K,hK,u.toHom.H j y,fun he ↦ hy ((u.toHom.bijective_H (fun x ↦ (u x).bijective) j).injective
    (he.trans (map_zero _).symm))⟩

lemma canonical_pull (p : Y ⟶ X) (hK : Nonempty (K.toMod.Equiv (TopExterior f d)))
    (jac : Nonempty (((p.map𝒪.pullMod (TopExterior f d)).twist B).Equiv (TopExterior (p ≫ f) d))) :
    Nonempty ((B * p.lineMap K).toMod.Equiv (TopExterior (p ≫ f) d)) := by
  obtain ⟨e⟩ := hK
  obtain ⟨u⟩ := jac
  let b := (p.map𝒪.isBC_mapLine K).liftEquiv (p.map𝒪.isBC_unitMod K.toMod)
  exact ⟨((b.trans (Adj.pull_equiv p e)).twist B).trans u⟩

#print axioms CanonicalLoss.exterior
#print axioms exterior_of_projective
#print axioms Survives.iso
#print axioms canonical_pull
end Q478.Power60
