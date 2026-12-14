import Q474.Geometry.PrimeDisplay
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta

namespace Q474.Geometry
noncomputable section

variable {K : Type} [Field K] {n m l : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
private theorem segre_step {X S : Scheme.{0}} {π : X ⟶ S}
    {ι κ : Type} [Finite ι] [Finite κ]
    {f : X ⟶ PSpace ι} (hf : IsImmersion (prod.lift π f)) (g : X ⟶ PSpace κ) :
    IsImmersion (prod.lift π (prod.lift f g ≫ PSpace.segre ι κ)) := by
  have : IsImmersion (prod.lift π (prod.lift f g) ≫ prod.map (𝟙 S) prod.fst) := by
    simpa [prod.lift_fst] using hf
  have : IsImmersion (prod.lift π (prod.lift f g)) :=
    .of_comp _ (prod.map (𝟙 S) prod.fst)
  have : IsImmersion (prod.map (𝟙 S) (PSpace.segre ι κ)) :=
    MorphismProperty.prod_map_mem (@IsImmersion : MorphismProperty Scheme)
      (by infer_instance) (by infer_instance)
  simpa using IsImmersion.comp (prod.lift π (prod.lift f g))
    (prod.map (𝟙 S) (PSpace.segre ι κ))

set_option backward.isDefEq.respectTransparency.types false in
theorem segre_tuple (Y : SchFT K) [IsProjective Y.π] {R U W : Y.X.Line}
    (r : Fin n → Y.X.Raw) (u : Fin m → Y.X.Raw) (w : Fin l → Y.X.Raw)
    (hr : R.Generates r) (hu : U.Generates u) (hw : W.Generates w) :
    ∃ (a : ℕ) (q : Fin a → Y.X.Raw) (e : ProjectiveEmbedding Y.π)
      (ρ : e.ι ≃ (((Fin a × Fin n) × Fin m) × Fin l)),
      PSpace.HasCoords e.j (fun i =>
        q (ρ i).1.1.1 * r (ρ i).1.1.2 * u (ρ i).1.2 * w (ρ i).2) := by
  classical
  obtain ⟨ι, hι, f, hf⟩ := IsProjective.embedding (f := Y.π)
  letI : Fintype ι := Fintype.ofFinite _
  let j := prod.lift (prod.lift (prod.lift f hr.hom ≫ PSpace.segre ι (Fin n))
    hu.hom ≫ PSpace.segre _ (Fin m)) hw.hom ≫ PSpace.segre _ (Fin l)
  have hi : IsImmersion (prod.lift Y.π j) :=
    segre_step (segre_step (segre_step (f := f) (π := Y.π)
      (by infer_instance) hr.hom) hu.hom) hw.hom
  have hp : IsProper (prod.lift Y.π j) :=
    (IsProper.comp_iff (g := prod.fst)).mp (by
      rw [prod.lift_fst]
      exact IsProjective.isProper Y.π)
  have hc : IsClosedImmersion (prod.lift Y.π j) :=
    ⟨⟨(prod.lift Y.π j).isEmbedding, (prod.lift Y.π j).isClosedMap.isClosed_range⟩⟩
  let e : ProjectiveEmbedding Y.π :=
    ⟨(((ι × Fin n) × Fin m) × Fin l), _, (Fintype.equivFin _).symm, j, hc⟩
  let ρ : e.ι ≃ (((Fin (Fintype.card ι) × Fin n) × Fin m) × Fin l) :=
    Equiv.prodCongr (Equiv.prodCongr (Equiv.prodCongr (Fintype.equivFin ι)
      (Equiv.refl _)) (Equiv.refl _)) (Equiv.refl _)
  refine ⟨Fintype.card ι, fun i => f.rawMap (PSpace.X ((Fintype.equivFin ι).symm i)),
    e, ρ, ?_⟩
  simpa [ρ, e, j] using
    ((((PSpace.hasCoords_pull_X f).segre hr.hasCoords).segre hu.hasCoords).segre hw.hasCoords)

end
end Q474.Geometry
