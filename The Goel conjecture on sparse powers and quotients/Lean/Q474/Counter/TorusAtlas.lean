import Q474.Counter.TorusContacts
import Q474.Counter.ContactPatch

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
theorem effective_torus_atlas :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ ESCH K Y,
      INPUT (a : K) (rel : List Rational.Code) (n : ℕ)
        (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (k m : ℕ),
      ALL (r : (Bool × Option ι) ≃ Fin k) (b : Option (Option ι) ≃ Fin m),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ getE (fun i => b.symm i) ⟶ₑ
      INPUT (q : Y ⟶ target (orbitShape b) (base (Sp K)))
        (I J : Y.X.IdealSheafData),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (j : Sp (AddMonoidAlgebra K (Option ι → ℤ)) ⟶ (target (orbitShape b) (base (Sp K))).X)
        (hj : j ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
        (_ : PSpace.HasCoords (j ≫ prod.snd) (fun i : Option (Option ι) =>
          i.elim 1 (fun a => (stratumUnits (𝟙 (Sp (AddMonoidAlgebra K (Option ι → ℤ)))) a).val)))
        [IsIntegral Y.X] (_ : IsProjective Y.π)
        (_ : ∀ (F : Type) [Field F] (z : (Sp (AddMonoidAlgebra K (Option ι → ℤ))).pt F)
          (y : Y.X.pt F), q.hom.pt y = j.pt z → y.support ∉ I.support)
        (_ : ∀ (F : Type) [Field F] (z : (Sp (AddMonoidAlgebra K (Option ι → ℤ))).pt F)
          (y : Y.X.pt F), q.hom.pt y = j.pt z → y.support ∈ J.support → ∃ i, z.toRingHom (p i) = 0),
      FIND v : (Σ e : ContactEmbedding Y, Fin e.1.n × ℕ × EqProjective × List Poly × List Poly),
        0 < v.2.2.1 ∧ ∃ (he : IsClosedImmersion v.1.2.hom),
        let B := shapeEmbedding v.1.2 he
        v.2.2.2.1.Encodes a B ∧ ((B.patch v.2.1).U : Set Y.X).Nonempty ∧
        ∃ (first : Homogeneous Y.π I.support) (second : Homogeneous Y.π J.support),
        first.embedding = B ∧ second.embedding = B ∧
        first.HasCode a (B.patch v.2.1) (chartContact B.n v.2.2.2.2.1) ∧
        second.HasCode a (B.patch v.2.1) (chartContact B.n v.2.2.2.2.2) ∧
        ∃ (us : Fin first.embedding.n → List (MvPolynomial (Fin k ⊕ Fin first.embedding.n) K))
          (vs : Fin second.embedding.n → List (MvPolynomial (Fin k ⊕ Fin second.embedding.n) K)),
        (∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q first.embedding i (us i)) ∧
        (∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q second.embedding i (vs i)) ∧
        PatchBound v.2.2.1 us first.equations 1 ∧
        PatchBound v.2.2.1 vs second.equations (MvPolynomial.rename r (torusPolynomial (∏ i, p i)))) := by
  eff_intro' ι K Y a rel n p k m r b q I J hgen ha hr j hj hc hproj hu hv
  eff_obtain e he := effective_contact_embedding K Y hproj
  all_goals try eff
  eff_obtain v h := effective_torus_contacts ι K Y a rel n p k m r b q e.1 e.2 I e.1 e.2 J
    hgen ha hr j hj hc he he hu hv
  all_goals try eff
  obtain ⟨hP,first,second,hf,hs,hq,_,h1,h2,rest⟩ := h
  rw [hf] at hq h1
  rw [hs] at h2
  eff_obtain i hi := effective_contact_patch K Y.X Y.π (shapeEmbedding e.2 he) a v.2.1.1 hq
  · eff
  · eff_change getE e.1.n
    eff
  · eff
  · eff
  eff_use ⟨e,i,v.1,v.2.1.1,v.2.1.2,v.2.2.2⟩
  · eff
  exact ⟨hP,he,hq,hi,first,second,hf,hs,h1 i,h2 i,rest⟩

end
end Q474.Counter
