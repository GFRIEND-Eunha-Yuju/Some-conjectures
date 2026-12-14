import Q474.Geometry.HeightDescent
import Q474.OrderedCodes
import Q474.Geometry.HeightQuery

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
set_option synthInstance.maxSize 3000

open OAI.NumberTheory.Vojta.Comparison
attribute [local instance] IsProjective.isProper

def polynomialHeightCert : HeightCert :=
  fun K _ _ a _ X Y p s f hf J t g hg j d h v =>
    ∃ (_ : IsIntegral Y.X) (_ : Smooth Y.π) (_ : IsProjective Y.π),
      HasNormalCrossings J ∧ 0 < d ∧
      let L := OAI.NumberTheory.Vojta.Geometry.logCanonical Y.π J.support
      let φ := p.hom ≫ (shapeEmbedding f hf).j
      let P := (shapeEmbedding g hg).patch j
      OAI.NumberTheory.Vojta.Geometry.Big (L^d / φ.lineMap (PSpace.O1 s.I)) ∧
      ∃ (M : Y.X.Line) (n m : ℕ) (r : Fin n → Y.X.Raw) (u : Fin m → Y.X.Raw)
        (b : Fin n → MvPolynomial (Fin t.n) K) (c : Fin m → MvPolynomial (Fin t.n) K)
        (w : Fin s.n → MvPolynomial (Fin t.n) K),
        (L*M).Generates r ∧ M.Generates u ∧
        PolynomialTuple P r b ∧ PolynomialTuple P u c ∧
        PolynomialTuple P (fun i => φ.rawMap (PSpace.X (s.enum.symm i))) w ∧
        orderedCodes a d b c w h v

set_option maxHeartbeats 2700000 in
theorem polynomialHeight_sound : HeightSound polynomialHeightCert := by
  intro K _ _ a rel hgen ha hr X Y p s f hf J hx hy hs hp he t g hg j d h v hn data
  obtain ⟨_,_,_,nc,hd,big,M,n,m,r,u,b,c,w,hrg,hug,hb,hc,hw,code⟩ := data
  let φ := p.hom ≫ (shapeEmbedding f hf).j
  let L := OAI.NumberTheory.Vojta.Geometry.logCanonical Y.π J.support
  let N := φ.lineMap (PSpace.O1 s.I)
  have ht : N.Generates (fun i => φ.rawMap (PSpace.X (s.enum.symm i))) := by
    refine ⟨fun i => (PSpace.generates_pull_X φ).reg _,?_⟩
    intro y
    obtain ⟨i,hi⟩ := (PSpace.generates_pull_X φ).exists_isUnit y
    exact ⟨s.enum i,by simpa only [Equiv.symm_apply_apply] using hi⟩
  have rep := represents_sheaf (L^d / N)
  obtain ⟨H,G,hh,hv,ht'⟩ := orderedCodes.sound
    (FixedRank.represents_logCanonicalBundle Y.π nc) d rep a r u _ hrg hug ht hb hc hw h v code
  refine ⟨nc,hd,_,rep.line,(rep.big_iff Y.π).mpr big,H,G,hh,hv,?_⟩
  intro F _ _ x
  rw [ht' F x]
  congr 1
  rw [projectiveHeight_eq (Set.finite_range _),projectiveHeight_eq (Set.finite_range _)]
  exact congrArg (fun z : ℝ => z / Module.finrank ℚ F)
    (Height.logHeight_comp_equiv s.enum.symm (fun i => x.eval (φ.rawMap (PSpace.X i))))

end
end Q474.Geometry
