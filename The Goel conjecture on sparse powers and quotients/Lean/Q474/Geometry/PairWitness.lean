import Q474.Geometry.BigViaPair
import Q474.OrderedCodesSemi

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry IsProjective.isProper
attribute [local effect] shapeN targetData targetArity shapes projData

def finShape (n : ℕ) : Shape := ⟨Fin n,n,.refl _⟩

theorem finShape_data : Can (INPUT n : ℕ, getE (finShape n)) := by
  eff_intro n
  eff_rep
  eff_change getE n
  eff

variable {K : Type} [Field K] {Y : SchFT K} {n m : ℕ}

abbrev projectiveArrow (Y : SchFT K) (n : ℕ) := Y ⟶ target (finShape n) (base (Sp K))
abbrev arrowMap (f : projectiveArrow Y n) : Y.X ⟶ PSpace (Fin n) := f.hom ≫ prod.snd
abbrev arrowLine (f : projectiveArrow Y n) := (arrowMap f).lineMap (PSpace.O1 (Fin n))

def liftArrow (Y : SchFT K) (f : Y.X ⟶ PSpace (Fin n)) : projectiveArrow Y n :=
  ⟨prod.lift Y.π f,by
    change prod.lift Y.π f ≫ prod.fst ≫ 𝟙 _ = _
    rw [prod.lift_fst_assoc,Category.comp_id]⟩

theorem arrowMap_lift (f : Y.X ⟶ PSpace (Fin n)) : arrowMap (liftArrow Y f) = f :=
  prod.lift_snd _ _

set_option maxHeartbeats 1800000 in
theorem pair_witness_iff [IsIntegral Y.X] [IsProjective Y.π]
    (e : ProjectiveEmbedding Y.π) (L N : Y.X.Line) (d : ℕ) (P : Patch Y.π)
    (b : Fin n → MvPolynomial (Fin P.n) K) (c : Fin m → MvPolynomial (Fin P.n) K) :
    (Big (L^d / N) ∧ ∃ (M : Y.X.Line) (r : Fin n → Y.X.Raw) (u : Fin m → Y.X.Raw),
      (L*M).Generates r ∧ M.Generates u ∧ PolynomialTuple P r b ∧ PolynomialTuple P u c) ↔
    ∃ (f : projectiveArrow Y n) (g : projectiveArrow Y m),
      (arrowLine f).Isomorphic (L * arrowLine g) ∧
      (∃ k : ℕ, 0 < k ∧ Eff (((arrowLine f / arrowLine g)^d / N)^k /
        e.j.lineMap (PSpace.O1 e.ι))) ∧
      PolynomialTuple P (fun i => (arrowMap f).rawMap (PSpace.X i)) b ∧
      PolynomialTuple P (fun i => (arrowMap g).rawMap (PSpace.X i)) c := by
  rw [generated_pair_iff]
  constructor
  · rintro ⟨hb,f,g,hi,hf,hg⟩
    refine ⟨liftArrow Y f,liftArrow Y g,?_⟩
    unfold arrowLine
    rw [arrowMap_lift,arrowMap_lift]
    exact ⟨hi,(big_via_pair e L N _ _ hi d).mp hb,hf,hg⟩
  · rintro ⟨f,g,hi,hb,hf,hg⟩
    exact ⟨(big_via_pair e L N _ _ hi d).mpr hb,arrowMap f,arrowMap g,hi,hf,hg⟩

end
end Q474.Geometry
