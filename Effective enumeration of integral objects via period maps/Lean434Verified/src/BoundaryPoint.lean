import OrderComparison

/-! # Closed complex points on individual components of the inverse boundary

Choose a point on precisely one branch, using the generic point to witness
nonemptiness and the Nullstellensatz to get a complex point. The transverse
order test can be performed at such points without an additional assumption
on multiplicities or the existence of suitable centres. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter OAI.NumberTheory.Vojta.Geometry Q478.Cover Q478.Cover.BoundaryInertia
open Scheme.IdealSheafData
open scoped Topology ENat
namespace Positive
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

namespace OrderComparison
variable {Z Y : SchFT ℂ} {μ : Z ⟶ Y} {E : Set Y.X} {ι : Type} [Fintype ι]
    {I : ι → Z.X.IdealSheafData} {b : ι → ℕ}

theorem exists_single_point (hs : (μ.hom ≫ Y.π).SNC I)
    (hir : ∀ i, IsIrreducible ((I i).support : Set Z.X)) (i : ι) :
    ∃ x : Z.ratPt, x.val.support ∈ (I i).support ∧
      ∀ j, j ≠ i → x.val.support ∉ (I j).support := by
  have := hs.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian (μ.hom ≫ Y.π)
  have lab := hs.cartierLabels hir
  let V : Set Z.X := ⋂ j : {j // j ≠ i}, ((I j.val).support : Set Z.X)ᶜ
  have ho : IsOpen V := isOpen_iInter_of_finite fun j => (I j.val).support.isClosed.isOpen_compl
  have hn : (((I i).support : Set Z.X) ∩ V).Nonempty := by
    refine ⟨(hir i).genericPoint, (lab.generic i).mem, Set.mem_iInter.mpr ?_⟩
    intro j hj
    exact j.property (lab.injective (lab.eq_of_mem (lab.coheight i) hj).symm)
  obtain ⟨x,hx,hV⟩ := SFT.exists_ratPt_mem (X := Z) hn
    ((I i).support.isClosed.isLocallyClosed.inter ho.isLocallyClosed)
  exact ⟨x,hx,fun j hj => (Set.mem_iInter.mp hV ⟨j,hj⟩)⟩

/-- A point of the smooth stratum, and genuine equations in both local rings. -/
structure Centre (μ : Z ⟶ Y) (E : Set Y.X) where
  x : Z.ratPt
  onBoundary : μ.hom x.val.support ∈ E
  t : Z.X.Os x.val.support
  regular : t ∈ nonZeroDivisors (Z.X.Os x.val.support)
  upstairs : (boundaryIdeal (μ.hom ⁻¹' E)).stalk x.val.support = Ideal.span {t}
  f : Y.X.Os (μ.hom x.val.support)
  downstairs : (boundaryIdeal E).stalk (μ.hom x.val.support) = Ideal.span {f}

/-- The exponent is chosen geometrically. No transverse germ is needed to
locate an actual point computing any prescribed divisorial order. -/
theorem exists_centre (h : NC Y.π E) (hs : SNC (μ.hom ≫ Y.π) (μ.hom ⁻¹' E))
    {r : ℕ} (hr : r ∈ boundaryOrders μ.hom E) :
    ∃ c : Centre μ E, ((boundaryIdeal E).comap μ.hom).stalk c.x.val.support =
      Ideal.span {c.t} ^ r := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  obtain ⟨n,I,b,hi,hir,hu,_,he⟩ := boundary_multiplicities μ.hom h hs
  obtain ⟨i,rfl⟩ := (boundaryOrders_eq_range hi hir hu he).le hr
  obtain ⟨x,hx,hV⟩ := exists_single_point hi hir i
  obtain ⟨t,ht,ht'⟩ := (hi.isCartier i).exists_stalk x.val.support
  obtain ⟨f,_,hf⟩ := h.isCartier.exists_stalk (μ.hom x.val.support)
  have hu' : (boundaryIdeal (μ.hom ⁻¹' E)).stalk x.val.support = Ideal.span {t} := by
    have eq : boundaryIdeal (μ.hom ⁻¹' E) = ∏ j, I j := boundaryIdeal_eq_prod hi hu
    rw [eq, stalk_prod, Finset.prod_eq_single i]
    · exact ht'
    · intro j _ hj
      rw [Ideal.one_eq_top]
      exact not_ne_iff.mp fun hn => hV j hj ((mem_support_iff_stalk_ne_top _).mpr hn)
    · simp
  exact ⟨⟨x,(hu _).mpr ⟨i,hx⟩,t,ht,hu',f,hf⟩, pullback_span he hV ht'⟩
end OrderComparison
#print axioms OrderComparison.exists_single_point
#print axioms OrderComparison.exists_centre
end
end Positive
