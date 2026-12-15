import CechAtlas

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace ZeroJoin
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} (D : Atlas S) {U A B : Type u}
  [CommRing U] [CommRing A] [CommRing B]

private theorem cancel_subring (C : Subring B)
    (eU : D.U ≅ Spec (CommRingCat.of U))
    (a b : Spec (CommRingCat.of C) ⟶ D.U)
    (h : Spec.map (CommRingCat.ofHom C.subtype) ≫ a =
      Spec.map (CommRingCat.ofHom C.subtype) ≫ b) : a = b := by
  apply (cancel_mono eU.hom).mp
  have he := congrArg (fun z => z ≫ eU.hom) h
  simp only [Category.assoc] at he
  let f := Spec.preimage (a ≫ eU.hom)
  let g := Spec.preimage (b ≫ eU.hom)
  have hf : Spec.map f = a ≫ eU.hom := Spec.map_preimage _
  have hg : Spec.map g = b ≫ eU.hom := Spec.map_preimage _
  rw [← hf, ← hg, ← Spec.map_comp, ← Spec.map_comp] at he
  have hh := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective he)
  have eq : f = g := by
    ext x
    exact congrArg (fun z => z.hom x) hh
  rw [← hf, ← hg, eq]

private theorem factor_projection (C : Subring B)
    (eR : D.R ≅ Spec (CommRingCat.of A))
    (eB : pullback D.t D.s ≅ Spec (CommRingCat.of B))
    (p : pullback D.t D.s ⟶ D.R)
    (h : Set.range (Spec.preimage (eB.inv ≫ p ≫ eR.hom)).hom ⊆ C) :
    ∃ a : Spec (CommRingCat.of C) ⟶ D.R,
      Spec.map (CommRingCat.ofHom C.subtype) ≫ a = eB.inv ≫ p := by
  let f := Spec.preimage (eB.inv ≫ p ≫ eR.hom)
  let g : A →+* C := f.hom.codRestrict C (fun x => h ⟨x, rfl⟩)
  have hg : CommRingCat.ofHom g ≫ CommRingCat.ofHom C.subtype = f := by
    ext x
    rfl
  refine ⟨Spec.map (CommRingCat.ofHom g) ≫ eR.inv, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp, hg]
  have hf : Spec.map f = eB.inv ≫ p ≫ eR.hom := Spec.map_preimage _
  rw [hf]
  simp

theorem closure_projections (eU : D.U ≅ Spec (CommRingCat.of U))
    (eR : D.R ≅ Spec (CommRingCat.of A))
    (eB : pullback D.t D.s ≅ Spec (CommRingCat.of B)) :
    Subring.closure (Set.range (Spec.preimage (eB.inv ≫ pullback.fst D.t D.s ≫ eR.hom)).hom ∪
      Set.range (Spec.preimage (eB.inv ≫ pullback.snd D.t D.s ≫ eR.hom)).hom) = ⊤ := by
  let C := Subring.closure (Set.range (Spec.preimage (eB.inv ≫ pullback.fst D.t D.s ≫ eR.hom)).hom ∪
    Set.range (Spec.preimage (eB.inv ≫ pullback.snd D.t D.s ≫ eR.hom)).hom)
  obtain ⟨a, ha⟩ := factor_projection D C eR eB (pullback.fst D.t D.s)
    (fun _ hx => Subring.subset_closure (Or.inl hx))
  obtain ⟨b, hb⟩ := factor_projection D C eR eB (pullback.snd D.t D.s)
    (fun _ hx => Subring.subset_closure (Or.inr hx))
  have h : a ≫ D.t = b ≫ D.s := by
    apply cancel_subring D C eU
    rw [← Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Category.assoc,
      pullback.condition]
  have hl : Spec.map (CommRingCat.ofHom C.subtype) ≫ pullback.lift a b h = eB.inv := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ha]
    · rw [Category.assoc, pullback.lift_snd, hb]
  let f := Spec.preimage (pullback.lift a b h ≫ eB.hom)
  have hf : Spec.map f = pullback.lift a b h ≫ eB.hom := Spec.map_preimage _
  have hr : Spec.map (f ≫ CommRingCat.ofHom C.subtype) = Spec.map (𝟙 (CommRingCat.of B)) := by
    rw [Spec.map_comp, hf, ← Category.assoc, hl, Iso.inv_hom_id, Spec.map_id]
  have hh := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective hr)
  apply top_unique
  intro x _
  have hx : (f.hom x : B) = x := congrArg (fun z => z.hom x) hh
  exact hx ▸ (f.hom x).property

end
end ZeroJoin
