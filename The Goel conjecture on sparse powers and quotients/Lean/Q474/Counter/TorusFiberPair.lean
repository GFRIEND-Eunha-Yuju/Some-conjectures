import Q474.Counter.FiberPair
import Q474.Counter.OrbitCode
import Q474.Arithmetic.TorusNonzeroCut

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

theorem graph_fiber_support {T X Y : Scheme.{0}} {n : ℕ} (e : T ⟶ X) [IsOpenImmersion e]
    (q : Y ⟶ X) {Z : Fin n → Scheme.{0}} (j : ∀ i, Z i ⟶ T)
    {F : Type} [Field F] (z : T.pt F) (y : Y.pt F) (hy : q.pt y = e.pt z) :
    y.support ∉ q ⁻¹' (Set.range e)ᶜ ∧
      (y.support ∈ q ⁻¹' ((Set.range e)ᶜ ∪ ⋃ i, e '' Set.range (j i)) →
        ∃ i, z.support ∈ Set.range (j i)) := by
  have he := congrArg Scheme.pt.support hy
  rw [Scheme.pt.support_pt,Scheme.pt.support_pt] at he
  have ha : q y.support ∈ Set.range e := ⟨z.support,he.symm⟩
  refine ⟨fun h => h ha,fun h => ?_⟩
  change q y.support ∉ Set.range e ∨ q y.support ∈ ⋃ i, e '' Set.range (j i) at h
  obtain ⟨i,x,hx,hxz⟩ := Set.mem_iUnion.mp (h.resolve_left (fun h' => h' ha))
  exact ⟨i,by rw [← e.isOpenEmbedding.injective (hxz.trans he)]; exact hx⟩

theorem effective_torus_product_poly :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ INPUT (n k : ℕ)
        (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (r : Bool × Option ι → Fin k),
      getE (MvPolynomial.rename r (torusPolynomial (∏ i, p i)))) := by
  eff_intro' ι K n k p r
  eff_have : getE (torusPolynomial (∏ i, p i))
  · eff_apply effective_torusPolynomial (Option ι) K (∏ i, p i) <;> eff
  eff

set_option maxHeartbeats 4500000 in
theorem effective_torus_fiber_pair :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ ESCH K Y,
      INPUT (a : K) (rel : List Rational.Code) (n : ℕ)
        (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (k m : ℕ),
      ALL (r : (Bool × Option ι) ≃ Fin k) (b : Option (Option ι) ≃ Fin m),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ getE (fun i => b.symm i) ⟶ₑ
      INPUT (q : Y ⟶ target (orbitShape b) (base (Sp K)))
        (s : Shape) (g : Y ⟶ target s (base (Sp K)))
        (qs : List (MvPolynomial (Fin s.n) K))
        (t : Shape) (h : Y ⟶ target t (base (Sp K)))
        (rs : List (MvPolynomial (Fin t.n) K)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (j : Sp (AddMonoidAlgebra K (Option ι → ℤ)) ⟶ (target (orbitShape b) (base (Sp K))).X)
        (hj : j ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
        (_ : PSpace.HasCoords (j ≫ prod.snd) (fun i : Option (Option ι) =>
          i.elim 1 (fun a => (stratumUnits (𝟙 (Sp (AddMonoidAlgebra K (Option ι → ℤ)))) a).val)))
        (hg : IsClosedImmersion g.hom) (hh : IsClosedImmersion h.hom)
        (A D : Set Y.X) (_ : (shapeEmbedding g hg).CutsOut A qs)
        (_ : (shapeEmbedding h hh).CutsOut D rs)
        (_ : ∀ (F : Type) [Field F] (z : (Sp (AddMonoidAlgebra K (Option ι → ℤ))).pt F)
          (y : Y.X.pt F), q.hom.pt y = j.pt z → y.support ∉ A)
        (_ : ∀ (F : Type) [Field F] (z : (Sp (AddMonoidAlgebra K (Option ι → ℤ))).pt F)
          (y : Y.X.pt F), q.hom.pt y = j.pt z → y.support ∈ D → ∃ i, z.toRingHom (p i) = 0),
      FIND P : ℕ, 0 < P ∧
        ∃ (us : Fin s.n → List (MvPolynomial (Fin k ⊕ Fin s.n) K))
          (vs : Fin t.n → List (MvPolynomial (Fin k ⊕ Fin t.n) K)),
        (∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q (shapeEmbedding g hg) i (us i)) ∧
        (∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q (shapeEmbedding h hh) i (vs i)) ∧
          PatchBound P us qs 1 ∧ PatchBound P vs rs (MvPolynomial.rename r (torusPolynomial (∏ i, p i)))) := by
  eff_intro' ι K Y a rel n p k m r b q s g qs t h rs hgen ha hr j hj hc hg hh A D hA hD hu hv
  eff_have : getE (orbitShape b)
  · eff_apply orbitShape_data ι m b <;> eff
  eff_have : getE (orbitAP K r)
  · eff_apply orbitAP_data K ι k r <;> eff
  eff_have : getE (orbitInclusion r j hj)
  · eff_apply orbitInclusion_data K ι k m r b j hj hc <;> eff
  have hu' : ∀ (F : Type) [Field F] (z : (orbitAP K r).obj.X.pt F) (y : Y.X.pt F),
      q.hom.pt y = (orbitInclusion r j hj).hom.pt z → y.support ∉ A := by
    intro F _ z y hy
    apply hu F ((orbitIso K r).hom.pt z) y
    rw [← Scheme.pt.pt_comp]
    exact hy
  eff_apply effective_fiber_pair K (target (orbitShape b) (base (Sp K))) Y a rel
    (orbitAP K r) (orbitInclusion r j hj) q s g qs t h rs
    (MvPolynomial.rename r (torusPolynomial (∏ i, p i))) hgen ha hr hg hh A D hA hD hu'
    (orbit_fiber_vanishes r j hj q p hv)
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff_change getE (MvPolynomial.rename (fun i => r i) (torusPolynomial (∏ i, p i)))
    eff_apply effective_torus_product_poly ι K n k p (fun i => r i) <;> eff

end
end Q474.Counter
