import Q474.Counter.TorusFiberPair
import Q474.Geometry.ChartContact
import Q474.Geometry.EffectiveGraph

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData


open Solvers

set_option synthInstance.maxSize 3000
set_option maxHeartbeats 6000000 in
theorem effective_torus_contacts :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ ESCH K Y,
      INPUT (a : K) (rel : List Rational.Code) (n : ℕ)
        (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (k m : ℕ),
      ALL (r : (Bool × Option ι) ≃ Fin k) (b : Option (Option ι) ≃ Fin m),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ getE (fun i => b.symm i) ⟶ₑ
      INPUT (q : Y ⟶ target (orbitShape b) (base (Sp K)))
        (s : Shape) (g : Y ⟶ target s (base (Sp K)))
        (I : Y.X.IdealSheafData)
        (t : Shape) (h : Y ⟶ target t (base (Sp K)))
        (J : Y.X.IdealSheafData),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (j : Sp (AddMonoidAlgebra K (Option ι → ℤ)) ⟶ (target (orbitShape b) (base (Sp K))).X)
        (hj : j ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
        (_ : PSpace.HasCoords (j ≫ prod.snd) (fun i : Option (Option ι) =>
          i.elim 1 (fun a => (stratumUnits (𝟙 (Sp (AddMonoidAlgebra K (Option ι → ℤ)))) a).val)))
        (hg : IsClosedImmersion g.hom) (hh : IsClosedImmersion h.hom)
        (_ : ∀ (F : Type) [Field F] (z : (Sp (AddMonoidAlgebra K (Option ι → ℤ))).pt F)
          (y : Y.X.pt F), q.hom.pt y = j.pt z → y.support ∉ I.support)
        (_ : ∀ (F : Type) [Field F] (z : (Sp (AddMonoidAlgebra K (Option ι → ℤ))).pt F)
          (y : Y.X.pt F), q.hom.pt y = j.pt z → y.support ∈ J.support → ∃ i, z.toRingHom (p i) = 0),
      FIND v : ℕ × (EqProjective × List Poly) × (EqProjective × List Poly),
        0 < v.1 ∧ ∃ (first : Homogeneous Y.π I.support) (second : Homogeneous Y.π J.support),
        first.embedding = shapeEmbedding g hg ∧ second.embedding = shapeEmbedding h hh ∧
        v.2.1.1.Encodes a first.embedding ∧ v.2.2.1.Encodes a second.embedding ∧
        (∀ i : Fin first.embedding.n, first.HasCode a (first.embedding.patch i)
          (chartContact first.embedding.n v.2.1.2)) ∧
        (∀ i : Fin second.embedding.n, second.HasCode a (second.embedding.patch i)
          (chartContact second.embedding.n v.2.2.2)) ∧
        ∃ (us : Fin first.embedding.n → List (MvPolynomial (Fin k ⊕ Fin first.embedding.n) K))
          (vs : Fin second.embedding.n → List (MvPolynomial (Fin k ⊕ Fin second.embedding.n) K)),
        (∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q first.embedding i (us i)) ∧
        (∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q second.embedding i (vs i)) ∧
        PatchBound v.1 us first.equations 1 ∧
        PatchBound v.1 vs second.equations (MvPolynomial.rename r (torusPolynomial (∏ i, p i)))) := by
  eff_intro' ι K Y a rel n p k m r b q s g I t h J hgen ha hr j hj hc hg hh hu hv
  eff_obtain u hu' := effective_projective_equations K a rel hgen hr Y s g hg
  all_goals try eff
  eff_obtain w hw := effective_projective_equations K a rel hgen hr Y t h hh
  all_goals try eff
  eff_obtain ps hp := effective_shape_cuts K a rel hgen hr Y s g I hg
  all_goals try eff
  eff_obtain qs hq := effective_shape_cuts K a rel hgen hr Y t h J hh
  all_goals try eff
  eff_have : getE (ps.map fun z => Poly.val z a s.n)
  · eff [effective_graph_polynomial]
  eff_have : getE (qs.map fun z => Poly.val z a t.n)
  · eff [effective_graph_polynomial]
  eff_obtain P hP := effective_torus_fiber_pair ι K Y a rel n p k m r b q
    s g (ps.map fun z => Poly.val z a s.n) t h (qs.map fun z => Poly.val z a t.n)
    hgen ha hr j hj hc hg hh I.support J.support (contact_cuts_out hp) (contact_cuts_out hq) hu hv
  all_goals try eff
  eff_use (P,(u,ps),(w,qs))
  · eff
  exact ⟨hP.1,⟨∅,shapeEmbedding g hg,_,contact_cuts_out hp⟩,
    ⟨∅,shapeEmbedding h hh,_,contact_cuts_out hq⟩,rfl,rfl,hu',hw,
    chartContact_valid _ _ _ _ hp,chartContact_valid _ _ _ _ hq,hP.2⟩

end
end Q474.Counter
