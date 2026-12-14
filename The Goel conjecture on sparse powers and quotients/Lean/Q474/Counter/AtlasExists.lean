import Q474.Counter.AtlasCode
import Q474.Counter.ResolvedTorus
import Q474.Geometry.ComparisonSlices
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Geometry
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
set_option synthInstance.maxSize 6000
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {k m n : ℕ}
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))

set_option maxHeartbeats 4500000 in
theorem atlas_exists (r : (Bool × Option α) ≃ Fin k) (b : Option (Option α) ≃ Fin m)
    (e : T ⟶ (target (orbitShape b) (base (Sp K))).X) [IsOpenImmersion e]
    (he : e ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
    (hφ : PSpace.HasCoords (e ≫ prod.snd)
      (fun i : Option (Option α) => i.elim 1 (fun a => (stratumUnits (𝟙 T) a).val)))
    (hmem : ∀ x : (target (orbitShape b) (base (Sp K))).X,
      x ∈ Set.range e ↔ ∀ i : Option (Option α), IsUnit (PSpace.relX (Sp K) i x))
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j)) :
    ∃ (Y V : SchFT K) (j : V ⟶ Y) (z : AtlasCode V Y r b), atlasPass r b e he p j z := by
  obtain ⟨Y,U,q,t,j,I,J,l,κ,a,Φ,hi,hs,hp',_,hn,ht,hj,hc,hI,hJ,h1,h2,hh,heff⟩ :=
    resolved_torus r b e he hφ hmem p hp hd
  letI : ∀ i, Fintype (κ i) := fun i => Fintype.ofEquiv _ (a i).symm
  obtain ⟨s,g,hg,o,n₁,n₂,n₃,n₄,R,S,V,W,ho,hr,hu,hq,test⟩ :=
    comparison_slices Y q I J l κ Φ heff
  obtain ⟨L,u,f,hL,hopen,eq⟩ := standard_refinement j hj g hg o ho
  refine ⟨Y,L,u ≫ j,⟨s,o,q,u ≫ t,g,f,I,J,l,⟨n₁,R⟩,⟨n₂,S⟩,⟨n₃,V⟩,⟨n₄,W⟩⟩,?_⟩
  have hfg : (u ≫ j) ≫ g = f ≫ standardMap K s o := by rw [Category.assoc,eq]
  refine ⟨hL,?_,?_,?_,hfg,⟨hi,hs,hp',hI,hJ,hg,ho,hr,hu,hq⟩,⟨h1,h2⟩,?_⟩
  · rw [comp_hom]; infer_instance
  · rw [comp_hom]; infer_instance
  · apply SFT.Hom.ext
    simp only [comp_hom,Category.assoc, hc]
    change u.hom ≫ ((t.hom ≫ (orbitIso K r).hom) ≫ e) =
      u.hom ≫ t.hom ≫ (orbitIso K r).hom ≫ e
    rw [Category.assoc]
  · apply support_columns_complete r p κ a Φ (u ≫ t) (u ≫ j) g hg o f hfg R S V W _ test
    intro F _ x i
    simp only [comp_hom,Category.assoc,Scheme.pt.pt_comp]
    simpa only [Scheme.pt.pt_comp] using hh F (u.hom.pt x) i

end
end Q474.Counter
