import AnalyticDisc

/-! # Every divisorial order is realised by a holomorphic arc

The data of the arc are geometric and contain no choice of analytic order.
The order is deduced by restricting the stalk identity to germs on the arc.
-/
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData
open scoped Topology ENat
namespace Positive.OrderComparison
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

variable {Z Y : SchFT ℂ} {μ : Z ⟶ Y} {E : Set Y.X}

structure Arc (μ : Z ⟶ Y) (E : Set Y.X) where
  p : ℂ → Z.X.pt ℂ
  hol : HolAt p 0
  basePoint : ∀ᶠ z in 𝓝 (0 : ℂ), Z.π.pt (p z) = Sp.pt (RingHom.id ℂ)
  hit : μ.hom (p 0).support ∈ E
  t : Z.X.Raw
  regular : Z.X.RegAt (p 0).support t
  upstairs : (boundaryIdeal (μ.hom ⁻¹' E)).stalk (p 0).support = Ideal.span {t (p 0).support}
  param : (fun z => (p z).eval t) =ᶠ[𝓝 (0 : ℂ)] id
  f : Y.X.Raw
  equation : Y.X.RegAt (μ.hom (p 0).support) f
  downstairs : (boundaryIdeal E).stalk (μ.hom (p 0).support) = Ideal.span {f (μ.hom (p 0).support)}

namespace Arc
variable (a : Arc μ E)

def trace (z : ℂ) : ℂ := (μ.hom.pt (a.p z)).eval a.f

theorem analytic : AnalyticAt ℂ a.trace 0 := by
  unfold trace
  simp only [Scheme.pt.eval_pt]
  exact ((a.equation.map μ.hom _).holAt_eval.comp a.hol).analyticAt

theorem order {r : ℕ} (hs : ((boundaryIdeal E).comap μ.hom).stalk (a.p 0).support =
    Ideal.span {a.t (a.p 0).support} ^ r) : analyticOrderAt a.trace 0 = (r : ℕ∞) := by
  obtain ⟨A,hA⟩ := discMap_of_hol a.hol rfl
  have ht := (hA a.t a.regular).trans a.param
  have hd : deriv (A.eval (a.t (a.p 0).support)) 0 ≠ 0 := by
    rw [ht.deriv_eq, deriv_id]; exact one_ne_zero
  rw [stalk_comap, a.downstairs, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow] at hs
  have eq : A.eval (μ.hom.mapOs (a.p 0).support (a.f (μ.hom (a.p 0).support))) =ᶠ[𝓝 (0 : ℂ)]
      a.trace := by
    unfold trace
    simp only [Scheme.pt.eval_pt]
    exact hA _ (a.equation.map μ.hom _)
  rw [← analyticOrderAt_congr eq]
  exact A.order_of_span_pow hs ht.eq_of_nhds hd
end Arc

/-- For each multiplicity, choose a complex point on a single component and
realise the multiplicity as the order of a local boundary function on a disc. -/
theorem exists_arc (h : NC Y.π E) (hs : SNC (μ.hom ≫ Y.π) (μ.hom ⁻¹' E))
    {r : ℕ} (hr : r ∈ boundaryOrders μ.hom E) :
    ∃ a : Arc μ E, analyticOrderAt a.trace 0 = (r : ℕ∞) := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  obtain ⟨n,I,b,hi,hir,hu,_,he⟩ := boundary_multiplicities μ.hom h hs
  obtain ⟨i,rfl⟩ := (boundaryOrders_eq_range hi hir hu he).le hr
  obtain ⟨x,hx,hV⟩ := exists_single_point hi hir i
  have hZ : Z.π.SNC I := μ.over ▸ hi
  obtain ⟨p,t,hp,h0,ho,ht,ht',heq⟩ := coordinate_arc hZ i hx
  have hd : boundaryIdeal (μ.hom ⁻¹' E) = ∏ j, I j := boundaryIdeal_eq_prod hi hu
  have hd' : (boundaryIdeal (μ.hom ⁻¹' E)).stalk x.val.support = Ideal.span {t x.val.support} := by
    rw [hd, stalk_prod, Finset.prod_eq_single i]
    · exact ht'
    · intro j _ hj
      rw [Ideal.one_eq_top]
      exact not_ne_iff.mp fun hn => hV j hj ((mem_support_iff_stalk_ne_top _).mpr hn)
    · simp
  obtain ⟨g,_,hg⟩ := h.isCartier.exists_stalk (μ.hom x.val.support)
  obtain ⟨f,hf,hfg⟩ := Y.X.exists_regAt g
  rw [← hfg] at hg
  have hbase : ∀ᶠ z in 𝓝 (0 : ℂ), Z.π.pt (p z) = Sp.pt (RingHom.id ℂ) :=
    ho.mono fun z hz => hz.trans x.property
  have hit := (hu _).mpr ⟨i,hx⟩
  have hh := pullback_span he hV ht'
  rw [← h0] at ht hd' hit hf hg hh
  let a : Arc μ E := ⟨p,hp,hbase,hit,t,ht,hd',heq,f,hf,hg⟩
  exact ⟨a,a.order hh⟩

#print axioms Arc.analytic
#print axioms Arc.order
#print axioms exists_arc
end
end Positive.OrderComparison
