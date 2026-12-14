import Q474.Geometry.GraphComparison

/-! Construct the pair and the effective comparison on a single model.
Only equations and projective coordinates on the original torus are used. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {T X Y : Scheme.{0}} {K ι : Type} [Field K] {n : ℕ}

theorem graphHyperplane_pull {β : Type} [Fintype β]
    (e : T ⟶ X) (π : X ⟶ Sp K) (φ : X ⟶ PSpace β) (c : β → K) :
    e.rawMap (graphHyperplane π φ c) = graphHyperplane (e ≫ π) (e ≫ φ) c := by
  simp only [graphHyperplane, map_sum, map_mul, Scheme.Hom.comp_spCoord,
    Scheme.Hom.comp_rawMap, RingHom.comp_apply]

private theorem smoothN_birat [IsIntegral Y] {π : X ⟶ Sp K} {p : Y ⟶ X}
    [Smooth (p ≫ π)] (h : SmoothN π n) (hb : Birat p) :
    SmoothN (p ≫ π) n := by
  obtain ⟨m, hm⟩ := constRdim (p ≫ π)
  have h' : SmoothN (p ≫ π) m := ⟨inferInstance, hm⟩
  obtain ⟨W, i, _, _, _, _⟩ := hb
  obtain ⟨_, w, rfl⟩ := (show Dense (Set.range i) from i.denseRange).nonempty
  have he := (h.precomp (i ≫ p)).rdim w
  rw [Category.assoc, (h'.precomp i).rdim] at he
  exact he ▸ h'

private theorem mapFn_atGen_rawMap [IsIntegral T] [IsIntegral Y]
    (j : T ⟶ Y) [IsDominant j] (p : Y ⟶ X) (f : X.Raw) :
    j.mapFn (Y.atGen (p.rawMap f)) = T.atGen ((j ≫ p).rawMap f) := by
  rw [← j.atGen_rawMap, Scheme.Hom.comp_rawMap]
  rfl

private theorem transfer_graph_coordinates [IsIntegral T] [IsIntegral Y]
    {U : Scheme.{0}} [IsIntegral U]
    (j : U ⟶ Y) [IsDominant j] (i : U ⟶ T) [IsDominant i]
    {p : Y ⟶ X} {e : T ⟶ X} (hp : j ≫ p = i ≫ e)
    (S : Finset (Fin n → ℤ)) (φ : T ⟶ PSpace ↥S) (Φ : Y ⟶ PSpace ↥S)
    (hφ : j ≫ Φ = i ≫ φ) (f : Fin n → X.Raw)
    (hcoord : ∀ a b : ↥S,
      T.atGen (φ.rawMap (PSpace.X a)) * (∏ l, T.atGen (e.rawMap (f l)) ^ b.val l) =
      T.atGen (φ.rawMap (PSpace.X b)) * (∏ l, T.atGen (e.rawMap (f l)) ^ a.val l))
    (a b : ↥S) :
    Y.atGen (Φ.rawMap (PSpace.X a)) * (∏ l, Y.atGen (p.rawMap (f l)) ^ b.val l) =
    Y.atGen (Φ.rawMap (PSpace.X b)) * (∏ l, Y.atGen (p.rawMap (f l)) ^ a.val l) := by
  apply j.mapFn.injective
  have he := congrArg i.mapFn (hcoord a b)
  simp only [map_mul, map_prod, map_zpow₀, mapFn_atGen_rawMap, hp, hφ] at he ⊢
  exact he

attribute [local instance] IsProjective.isProper

set_option maxHeartbeats 4500000 in
theorem resolved_graph_comparison [CharZero K] [IsIntegral T] [IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] (h : SmoothN π n)
    (e : T ⟶ X) [IsOpenImmersion e] [IsDominant e]
    [Smooth (e ≫ π)] {B : X.IdealSheafData} (hb : B.IsCartier)
    (he : (B.support : Set X) = (Set.range e)ᶜ)
    [Fintype ι] {Z : ι → Scheme.{0}} [∀ i, IsIntegral (Z i)]
    (j : ∀ i, Z i ⟶ T) [∀ i, IsClosedImmersion (j i)]
    (hc : ∀ i, (j i).ker.IsCartier)
    (hd : ∀ i l, i ≠ l → ¬ Set.range (j i) ⊆ Set.range (j l))
    (hp : ∀ i, Set.range (j i) ≠ Set.univ)
    (f : Fin n → X.Raw) (hf : ∀ i, X.RegOn (Set.range e) (f i))
    (hu : ∀ i x, x ∈ Set.range e → IsUnit (f i x))
    (S : ι → Finset (Fin n → ℤ)) (φ : ∀ i, T ⟶ PSpace ↥(S i))
    (c : ι → (Fin n → ℤ) → K) (hcoeff : ∀ i a, a ∈ S i → c i a ≠ 0)
    (hcoord : ∀ i (a b : ↥(S i)),
      T.atGen ((φ i).rawMap (PSpace.X a)) * (∏ l, T.atGen (e.rawMap (f l)) ^ b.val l) =
      T.atGen ((φ i).rawMap (PSpace.X b)) * (∏ l, T.atGen (e.rawMap (f l)) ^ a.val l))
    (hcut : ∀ i, Cuts (j i).ker ((φ i).lineMap (PSpace.O1 ↥(S i)))
      (graphHyperplane (e ≫ π) (φ i) (fun a => c i a.val))) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤ →
    let U := isolatedOpen (e ≫ π) (fun i => (j i).ker)
    let g := U.ι ≫ e
    ∃ (M : Resolution.Model (g ≫ π)) (p : M.Y ⟶ X)
      (Φ : ∀ i, M.Y ⟶ PSpace ↥(S i)) (l : ℕ),
      let A := p ⁻¹' (Set.range e)ᶜ
      let D := p ⁻¹' ((Set.range e)ᶜ ∪ ⋃ i, e '' Set.range (j i))
      M.Resolves g π p ∧ Resolves π (Set.range g)ᶜ p ∧
      (∀ i, M.j ≫ Φ i = U.ι ≫ φ i) ∧ SNC (p ≫ π) A ∧ SNC (p ≫ π) D ∧
      Eff (logCanonical (p ≫ π) A ^ l * logCanonical (p ≫ π) D /
        (∏ i, (Φ i).lineMap (PSpace.O1 ↥(S i)))) := by
  let _ := π.spFn.toAlgebra
  intro hgen U g
  obtain ⟨M, p, hr, hI, hv, _, _, chain, hA, hD, hsub, hpair, Φ, hΦ⟩ :=
    resolveGraphPair π e hb he j hc hd hp (fun i => ↥(S i)) φ
  have := hv.integral
  have := hv.projective
  have := hv.snc.smooth
  have := QuasiCompact.compactSpace_of_compactSpace (p ≫ π)
  have := quasiSeparatedSpace_of_quasiSeparated (p ≫ π)
  have hdom : IsDominant M.j := ⟨M.dense⟩
  have hn : Nonempty U := by
    obtain ⟨_, u, _⟩ := (show Dense (Set.range M.j) from M.dense).nonempty
    exact ⟨u⟩
  have hi : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have hdU : IsDominant U.ι := by
    exact ⟨U.isOpen.dense ⟨(Classical.arbitrary U).val, (Classical.arbitrary U).property⟩
      |>.mono (fun x hx => ⟨⟨x, hx⟩, rfl⟩)⟩
  have hg : p (genericPoint M.Y) ∈ Set.range g := by
    exact hr.preimage.ge ⟨genericPoint U.toScheme, M.j.genericPoint_map⟩
  rw [← hr.over] at hA hD
  have k : SNCN (p ≫ π) (p ⁻¹' (Set.range e)ᶜ) n :=
    ⟨hA, smoothN_birat h hv.birat⟩
  have heq := fun i => transfer_graph_coordinates M.j U.ι hr.comm
    (S i) (φ i) (Φ i) (hΦ i) f (hcoord i)
  have hcuts (i : ι) :
      Cuts ((j i).ker.comap U.ι) (U.ι.lineMap ((φ i).lineMap (PSpace.O1 ↥(S i))))
        (M.j.rawMap (graphHyperplane (p ≫ π) (Φ i) (fun a => c i a.val))) := by
    rw [graphHyperplane_pull, hΦ, ← Category.assoc, hr.comm, Category.assoc,
      ← graphHyperplane_pull]
    exact (hcut i).comap U.ι
  obtain ⟨l, hl⟩ := graph_comparison hv.birat h k hD hsub chain hg f hf hu S Φ c hcoeff
    heq (fun y hy => graph_product_dvd_boundarySection M hI hcuts (hr.preimage.le hy)) hgen
  refine ⟨M, p, Φ, l, hr, hv, hΦ, hA, ?_, ?_⟩
  · rw [← hpair]
    exact hD
  · rw [← hpair]
    exact hl

end Q474.Geometry
