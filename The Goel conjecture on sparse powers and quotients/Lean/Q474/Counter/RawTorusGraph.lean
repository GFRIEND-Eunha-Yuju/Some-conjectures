import Q474.Geometry.TorusGraph

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Counter
open Q474.Geometry
open scoped Classical
noncomputable section
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {r : ℕ}
attribute [local instance] IsProjective.isProper
local notation "T" => Sp (AddMonoidAlgebra K (α → ℤ))
local notation "P" => Sp K ⨯ PSpace (Option α)

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 9000000 in
theorem raw_torus_graph (e : T ⟶ P) [IsOpenImmersion e]
    (heπ : e ≫ prod.fst = Sp.map singleZeroRingHom)
    (hφ : PSpace.HasCoords (e ≫ prod.snd)
      (fun j : Option α => j.elim 1 (fun i => (stratumUnits (𝟙 T) i).val)))
    (hmem : ∀ x : ↥(P), x ∈ Set.range e ↔ ∀ i, IsUnit (PSpace.relX (Sp K) i x))
    (p : Fin r → AddMonoidAlgebra K (α → ℤ)) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j)) :
    ∃ (Z : Fin r → Scheme.{0}) (j : ∀ i, Z i ⟶ T)
      (U : (T).Opens) (Y : Scheme.{0}) (q : Y ⟶ P) (v : U.toScheme ⟶ Y)
      (κ : Fin r → Type) (a : ∀ i, κ i ≃ ↥(p i).coeff.support)
      (Φ : ∀ i, Y ⟶ PSpace (κ i)) (l : ℕ),
      let A := q ⁻¹' (Set.range e)ᶜ
      let D := q ⁻¹' ((Set.range e)ᶜ ∪ ⋃ i, e '' Set.range (j i))
      IsIntegral Y ∧ Smooth (q ≫ prod.fst) ∧ IsProjective (q ≫ prod.fst) ∧ Birat q ∧
      Nonempty U.toScheme ∧ IsOpenImmersion v ∧ v ≫ q = U.ι ≫ e ∧
      SNC (q ≫ prod.fst) A ∧ SNC (q ≫ prod.fst) D ∧
      (∀ (F : Type) [Field F] (z : (T).pt F) (i : Fin r),
        z.support ∈ Set.range (j i) → z.toRingHom (p i) = 0) ∧
      (∀ (F : Type) [Field F] (x : U.toScheme.pt F) (i : Fin r),
        ∃ c : F, c ≠ 0 ∧ ∀ z : κ i,
          c * (v.pt x).eval ((Φ i).rawMap (PSpace.X z)) =
            (U.ι.pt x).toRingHom (single (a i z).val 1)) ∧
      Eff (logCanonical (q ≫ prod.fst) A ^ l * logCanonical (q ≫ prod.fst) D /
        ∏ i, (Φ i).lineMap (PSpace.O1 (κ i))) := by
  obtain ⟨hX,hπ,_⟩ := projective_torus_ambient K α
  have : IsDominant e :=
    ⟨e.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let π : P ⟶ Sp K := prod.fst
  let φ : P ⟶ PSpace (Option α) := prod.snd
  have : Mono (prod.lift π φ) := by unfold π φ; rw [prod.lift_fst_snd]; infer_instance
  let u := stratumUnits (𝟙 T)
  obtain ⟨B, f, hb, hB, hf, hu, hfe, hgen⟩ :=
    torus_frame π φ e u (stratumUnits_regular _) hφ hmem
  obtain ⟨Z, j, hZ, hj, hcart, hdis, hproper, hstalk, hz⟩ := prime_labels p hp hd
  let S := fun i => (p i).coeff.support
  let c := fun i a => (p i).coeff a
  have hs (i) : (S i).Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => (hp i).ne_zero (coeff_eq_zero.mp h))
  have hcoeff (i a) (ha : a ∈ S i) : c i a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hcut (i) (x) : (j i).ker.stalk x = Ideal.span
      {(∑ a ∈ S i, (e ≫ π).spCoord (c i a) * (sectionCharacter u a).val) x} := by
    have eq := stratumUnits_polynomial (𝟙 T) (p i)
    rw [Category.id_comp, Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap, RingHom.id_apply] at eq
    rw [hstalk, eq]
    unfold π
    rw [heπ]
  let d := (Fintype.equivFin α).symm
  let w : (α → ℤ) ≃ (Fin (Fintype.card α) → ℤ) :=
    { toFun := fun a => a ∘ d
      invFun := fun a => a ∘ d.symm
      left_inv := fun a => by funext i; simp
      right_inv := fun a => by funext i; simp }
  let S' := fun i => (S i).map w.toEmbedding
  have heval (a) : sectionCharacter (u ∘ d) (w a) = sectionCharacter u a :=
    Fintype.prod_equiv d _ _ (fun _ => rfl)
  have hs' (i) : (S' i).Nonempty := (hs i).map
  have hc' (i) (b) (h : b ∈ S' i) : c i (w.symm b) ≠ 0 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hcoeff i a ha
  have hcut' (i) (x) : (j i).ker.stalk x = Ideal.span
      {(∑ a ∈ S' i, (e ≫ π).spCoord (c i (w.symm a)) *
        (sectionCharacter (u ∘ d) a).val) x} := by
    simp only [S', Finset.sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply, heval]
    exact hcut i x
  have hgen' : letI := π.spFn.toAlgebra
      IntermediateField.adjoin K (Set.range fun i => (P).atGen ((f ∘ d) i)) = ⊤ := by
    let _ := π.spFn.toAlgebra
    have hr : Set.range (fun i => (P).atGen ((f ∘ d) i)) =
        Set.range (fun i => (P).atGen (f i)) :=
      d.surjective.range_comp (fun i => (P).atGen (f i))
    rw [hr]
    exact hgen
  choose ψ hψ hcoord hcuts using fun i =>
    monomial_graph (e ≫ π) (u ∘ d) (fun i => stratumUnits_regular (𝟙 T) (d i))
      (S' i) (hs' i) (fun a => c i (w.symm a)) (hcut' i)
  obtain ⟨M,q,Φ,l,hr,hv,hΦ,hA,hD,heff⟩ :=
    resolved_graph_comparison π hπ e hb hB j hcart hdis hproper (f ∘ d)
      (fun i => hf (d i)) (fun i => hu (d i)) S' ψ (fun i a => c i (w.symm a)) hc'
      (by simp only [Function.comp_apply,hfe]; exact hcoord) hcuts hgen'
  have := hv.integral
  have := hv.projective
  let U := isolatedOpen (e ≫ π) (fun i => (j i).ker)
  have hn : Nonempty U.toScheme := by
    obtain ⟨_,x,_⟩ := (show Dense (Set.range M.j) from M.dense).nonempty
    exact ⟨x⟩
  let a (i) : ↥(S' i) ≃ ↥(S i) :=
    { toFun := fun z => ⟨w.symm z.val, by
        obtain ⟨b,hb,he⟩ := Finset.mem_map.mp z.property
        rw [← he,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
        exact hb⟩
      invFun := fun z => ⟨w z.val,Finset.mem_map.mpr ⟨z.val,z.property,rfl⟩⟩
      left_inv := fun z => Subtype.ext (w.apply_symm_apply z.val)
      right_inv := fun z => Subtype.ext (w.symm_apply_apply z.val) }
  refine ⟨Z,j,U,M.Y,q,M.j,fun i => ↥(S' i),a,Φ,l,hv.integral,hv.snc.smooth,
    hv.projective,hv.birat,hn,inferInstance,hr.comm,hA,hD,hz,?_,heff⟩
  intro F _ x i
  refine ⟨(U.ι.pt x).eval (hψ i).unit.val,((hψ i).unit.isUnit.map (U.ι.pt x).eval).ne_zero,?_⟩
  intro z
  have he : (Φ i).pt (M.j.pt x) = (ψ i).pt (U.ι.pt x) := by
    rw [← Scheme.pt.pt_comp,hΦ,Scheme.pt.pt_comp]
  rw [← Scheme.pt.eval_pt (Φ i),he,Scheme.pt.eval_pt (ψ i),← map_mul,(hψ i).unit_mul]
  have hchar : sectionCharacter (u ∘ d) z.val = sectionCharacter u (a i z).val := by
    have h := heval (w.symm z.val)
    rw [w.apply_symm_apply] at h
    exact h
  rw [hchar]
  change (U.ι.pt x).eval (sectionCharacter (stratumUnits (𝟙 T)) (a i z).val).val = _
  rw [← stratumUnits_monomial,Scheme.Hom.eval_spCoord,Scheme.pt.pt_id]

end
end Q474.Counter
