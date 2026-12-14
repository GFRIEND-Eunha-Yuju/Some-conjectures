import Q474.Geometry.ComparisonRaw

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section

variable {K : Type} [Field K] [NumberField K] {s : Shape} {n : ℕ}
attribute [local instance] IsProjective.isProper

set_option maxHeartbeats 4500000 in
theorem comparison_slices (Y : SchFT K) [IsIntegral Y.X] [IsProjective Y.π]
    (q : Y ⟶ target s (base (Sp K))) (I J : Y.X.IdealSheafData) (l : ℕ)
    (κ : Fin n → Type) [∀ i, Fintype (κ i)] (Φ : ∀ i, Y.X ⟶ PSpace (κ i))
    (heff : Eff (logCanonical Y.π I.support ^ l * logCanonical Y.π J.support /
      ∏ i, (Φ i).lineMap (PSpace.O1 (κ i)))) :
    ∃ (t : Shape) (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
      (j : Fin t.n) (a b c d : ℕ) (B : Fin a → MvPolynomial (Fin t.n) K)
      (C : Fin b → MvPolynomial (Fin t.n) K) (D : Fin c → MvPolynomial (Fin t.n) K)
      (E : Fin d → MvPolynomial (Fin t.n) K),
      (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty ∧
      lineTuple I ((shapeEmbedding g hg).patch j) B C ∧
      lineTuple J ((shapeEmbedding g hg).patch j) D E ∧
      (∃ w, PolynomialTuple ((shapeEmbedding g hg).patch j)
        (fun i => (coordMap q).rawMap (PSpace.X (s.enum.symm i))) w) ∧
      ∀ (F : Type) [Field F] [Algebra K F] (x : Y.X.pt F),
        Y.π.pt x = Sp.pt (algebraMap K F) → x.support ∈ ((shapeEmbedding g hg).patch j).U →
        ∀ T : ∀ i, κ i → F,
          (∀ i, ∃ a : F, a ≠ 0 ∧ ∀ z, a * x.eval ((Φ i).rawMap (PSpace.X z)) = T i z) →
          columnTest l
            (fun i => (B i).eval₂ (algebraMap K F) (((shapeEmbedding g hg).patch j).ev x))
            (fun i => (C i).eval₂ (algebraMap K F) (((shapeEmbedding g hg).patch j).ev x))
            (fun i => (D i).eval₂ (algebraMap K F) (((shapeEmbedding g hg).patch j).ev x))
            (fun i => (E i).eval₂ (algebraMap K F) (((shapeEmbedding g hg).patch j).ev x)) T := by
  classical
  let L := logCanonical Y.π I.support
  let N := logCanonical Y.π J.support
  let M := fun i => (Φ i).lineMap (PSpace.O1 (κ i))
  let t := fun i j => (Φ i).rawMap (PSpace.X j)
  obtain ⟨z,hz,hz₀⟩ := eff_iff_atGen.mp heff
  obtain ⟨τ,hτ,u,pick,hu,hpick⟩ := product_picks M κ t
    (fun i => PSpace.generates_pull_X (Φ i)) Finset.univ
  obtain ⟨A,R,S,hR,hS,r,s₀,hr,hs⟩ := generating_pair Y.π L
  obtain ⟨W,μ,ν,hμ,hν,v,w,hv,hw⟩ := generating_pair Y.π (L^l * N / ∏ i, M i)
  obtain ⟨hpos,hneg⟩ := comparison_columns l z hz r s₀ u v w hr hs hu hv hw
  obtain ⟨i,hgen,hn⟩ := marked_positive l s₀ u v z w hs hu hw hz₀
  let e := (Fintype.equivFin R).symm
  let f := (Fintype.equivFin S).symm
  let h := (Fintype.equivFin ((S × τ) × (μ ⊕ ν))).symm
  let k := (Fintype.equivFin (R × ν)).symm
  let pos := comparisonPositive l s₀ u v z w
  let neg := comparisonNegative l r w
  have hr' := numbered_generates hr e
  have hs' := numbered_generates hs f
  have hp' := numbered_generates (r := pos) hpos h
  have hn' := numbered_generates (r := neg) hneg k
  have hi : Y.X.atGen ((pos ∘ h) (h.symm i)) ≠ 0 := by
    rw [Function.comp_apply,Equiv.apply_symm_apply]
    exact hgen
  obtain ⟨T,g,hg,j,B,C,D,E,Z,hj,hB,hC,hD,hE,hZ,hne⟩ :=
    five_slices Y _ _ _ _ _ hr' hs' hp' hn' (error_generates q) (h.symm i) hi
  refine ⟨T,g,hg,j,_,_,_,_,B,C,D,E,hj,(lineTuple_iff _ _ _ _).mpr
    ⟨_,_,_,hr',hs',hB,hC⟩,(lineTuple_iff _ _ _ _).mpr ⟨_,_,_,hp',hn',hD,hE⟩,⟨Z,hZ⟩,?_⟩
  intro F _ _ x hx hx' U hU
  have hnx := hne F x hx'
  rw [Function.comp_apply,Equiv.apply_symm_apply] at hnx
  exact tuple_column_transfer ((shapeEmbedding g hg).patch j) l r s₀ pos neg e f h k
    hB hC hD hE x hx hx' U
    (comparison_raw_test l r s₀ u v z w t pick hpick x (hn F x hnx) U hU)

end
end Q474.Geometry
