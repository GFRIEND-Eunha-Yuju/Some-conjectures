import Q474.Counter.RawTorusGraph
import Q474.Counter.LabelSupport
import Q474.Presentation

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta
open Q474.Geometry
namespace Q474.Counter
open ProjectiveTest AGFrame
open scoped Classical
noncomputable section
attribute [local instance] IsProjective.isProper
set_option synthInstance.maxSize 6000
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {k h n : ℕ}
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))

set_option maxHeartbeats 5000000 in
theorem resolved_torus (r : (Bool × Option α) ≃ Fin k) (b : Option (Option α) ≃ Fin h)
    (e : T ⟶ (target (orbitShape b) (base (Sp K))).X) [IsOpenImmersion e]
    (heπ : e ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
    (hφ : PSpace.HasCoords (e ≫ prod.snd)
      (fun i : Option (Option α) => i.elim 1 (fun a => (stratumUnits (𝟙 T) a).val)))
    (hmem : ∀ x : (target (orbitShape b) (base (Sp K))).X,
      x ∈ Set.range e ↔ ∀ i : Option (Option α), IsUnit (PSpace.relX (Sp K) i x))
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j)) :
    ∃ (Y U : SchFT K) (q : Y ⟶ target (orbitShape b) (base (Sp K)))
      (t : U ⟶ (orbitAP K r).obj) (j : U ⟶ Y) (I J : Y.X.IdealSheafData) (l : ℕ)
      (κ : Fin n → Type) (a : ∀ i, κ i ≃ ↥(p i).coeff.support)
      (Φ : ∀ i, Y.X ⟶ PSpace (κ i)),
      IsIntegral Y.X ∧ Smooth Y.π ∧ IsProjective Y.π ∧ OAI.NumberTheory.Vojta.Geometry.Birat q.hom ∧
      Nonempty U.X ∧ IsOpenImmersion t.hom ∧ IsOpenImmersion j.hom ∧
      j.hom ≫ q.hom = (t.hom ≫ (orbitIso K r).hom) ≫ e ∧
      HasNormalCrossings I ∧ HasNormalCrossings J ∧
      LabelSupport e q I.support 1 ∧ LabelSupport e q J.support (∏ i, p i) ∧
      (∀ (F : Type) [Field F] (u : U.X.pt F) (i : Fin n),
        ∃ c : F, c ≠ 0 ∧ ∀ z : κ i,
          c * (j.hom.pt u).eval ((Φ i).rawMap (PSpace.X z)) =
            ((t.hom ≫ (orbitIso K r).hom).pt u).toRingHom (single (a i z).val 1)) ∧
      Eff (logCanonical Y.π I.support ^ l * logCanonical Y.π J.support /
        ∏ i, (Φ i).lineMap (PSpace.O1 (κ i))) := by
  let X := target (orbitShape b) (base (Sp K))
  have hx : X.π = prod.fst := Category.comp_id _
  have he : e ≫ prod.fst = Sp.map singleZeroRingHom := by rw [← hx]; exact heπ
  obtain ⟨Z,w,V,R,f,v,κ,a,Φ,l,hi,hs,hp',hb,hn,hv,hc,hA,hD,hz,hh,heff⟩ :=
    raw_torus_graph e he hφ hmem p hp hd
  have : IsSFT (f ≫ prod.fst) := {}
  let Y : SchFT K := ⟨R,f ≫ prod.fst⟩
  let q : Y ⟶ X := ⟨f,by change f ≫ X.π = f ≫ prod.fst; rw [hx]⟩
  have : IsLocallyNoetherian R := SFT.instLocallyNoetherian Y
  have : IsSFT (v ≫ f ≫ prod.fst) := {}
  let U : SchFT K := ⟨V.toScheme,v ≫ f ≫ prod.fst⟩
  let j : U ⟶ Y := ⟨v,rfl⟩
  let t : U ⟶ (orbitAP K r).obj := ⟨V.ι ≫ (orbitIso K r).inv,by
    change _ = v ≫ f ≫ prod.fst
    rw [← orbitIso_over,Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc v,hc,
      Category.assoc,he]⟩
  have ht : t.hom ≫ (orbitIso K r).hom = V.ι := by
    change (V.ι ≫ (orbitIso K r).inv) ≫ _ = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hto : IsOpenImmersion t.hom := by
    change IsOpenImmersion (V.ι ≫ (orbitIso K r).inv)
    infer_instance
  let A := f ⁻¹' (Set.range e)ᶜ
  let D := f ⁻¹' ((Set.range e)ᶜ ∪ ⋃ i, e '' Set.range (w i))
  let I := vanishing A
  let J := vanishing D
  obtain ⟨ncI,hI⟩ := snc_on_support (f ≫ prod.fst) A hA
  obtain ⟨ncJ,hJ⟩ := snc_on_support (f ≫ prod.fst) D hD
  change (I.support : Set R) = A at hI
  change (J.support : Set R) = D at hJ
  obtain ⟨h1,h2,_⟩ := graph_label_support e q w p hz
  refine ⟨Y,U,q,t,j,I,J,l,κ,a,Φ,hi,hs,hp',hb,hn,hto,hv,?_,ncI,ncJ,?_,?_,?_,?_⟩
  · rw [ht]; exact hc
  · rw [hI]; exact h1
  · rw [hJ]; exact h2
  · rw [ht]; exact hh
  · rw [hI,hJ]; exact heff

end
end Q474.Counter
