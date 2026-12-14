import Q474.Geometry.PairWitness
import Q474.Geometry.PolynomialTupleSemi

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta (HasNormalCrossings)
open OAI.NumberTheory.Vojta.Geometry
open Q474.Decision Q474.Decision.FieldCode
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
variable {K : Type} [Field K] [NumberField K] {X Y : SchFT K} {s t : Shape}
    [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]

abbrev coordMap (f : Y ⟶ target s (base (Sp K))) : Y.X ⟶ PSpace s.I := f.hom ≫ prod.snd
abbrev coordLine (f : Y ⟶ target s (base (Sp K))) := (coordMap f).lineMap (PSpace.O1 s.I)

def lineTest (J : Y.X.IdealSheafData) {n m : ℕ} (r : projectiveArrow Y n)
    (u : projectiveArrow Y m) : Prop :=
  (arrowLine r).Isomorphic (logCanonical Y.π J.support * arrowLine u)

def sectionTest (f : Y ⟶ target s (base (Sp K))) (g : Y ⟶ target t (base (Sp K)))
    {n m : ℕ} (r : projectiveArrow Y n) (u : projectiveArrow Y m) (d k : ℕ) : Prop :=
  Eff (((arrowLine r / arrowLine u)^d / coordLine f)^k / coordLine g)

def finiteHeightData (a : K) (f : Y ⟶ target s (base (Sp K))) (J : Y.X.IdealSheafData)
    (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (j : Fin t.n) (d : ℕ) (h v : HeightCode) : Prop :=
  HasNormalCrossings J ∧ 0 < d ∧
  ∃ (n m : ℕ) (r : projectiveArrow Y n) (u : projectiveArrow Y m)
    (b : Fin n → MvPolynomial (Fin t.n) K) (c : Fin m → MvPolynomial (Fin t.n) K)
    (w : Fin s.n → MvPolynomial (Fin t.n) K),
    lineTest J r u ∧ (∃ k : ℕ, 0 < k ∧ sectionTest f g r u d k) ∧
    PolynomialTuple ((shapeEmbedding g hg).patch j) (fun i => (arrowMap r).rawMap (PSpace.X i)) b ∧
    PolynomialTuple ((shapeEmbedding g hg).patch j) (fun i => (arrowMap u).rawMap (PSpace.X i)) c ∧
    PolynomialTuple ((shapeEmbedding g hg).patch j)
      (fun i => (coordMap f).rawMap (PSpace.X (s.enum.symm i))) w ∧
    orderedCodes a d b c w h v

set_option maxHeartbeats 3000000 in
theorem finiteHeightData_iff (a : K) (rel : List Rational.Code) (p : Y ⟶ X)
    (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom) (J : Y.X.IdealSheafData)
    (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (j : Fin t.n) (d : ℕ) (h v : HeightCode) :
    polynomialHeightCert K a rel X Y p s f hf J t g hg j d h v ↔
      finiteHeightData a (p ≫ f) J g hg j d h v := by
  have he : p.hom ≫ (shapeEmbedding f hf).j = coordMap (p ≫ f) := (Category.assoc _ _ _).symm
  unfold polynomialHeightCert
  simp only [he]
  let e := shapeEmbedding g hg
  let L := logCanonical Y.π J.support
  constructor
  · rintro ⟨_,_,_,nc,hd,hb,M,n,m,r,u,b,c,w,hr,hu,h₁,h₂,h₃,code⟩
    obtain ⟨R,U,hi,hs,hr',hu'⟩ := (pair_witness_iff e L (coordLine (p ≫ f)) d
      (e.patch j) b c).mp ⟨hb,M,r,u,hr,hu,h₁,h₂⟩
    exact ⟨nc,hd,n,m,R,U,b,c,w,hi,hs,hr',hu',h₃,code⟩
  · rintro ⟨nc,hd,n,m,R,U,b,c,w,hi,hs,hr',hu',h₃,code⟩
    obtain ⟨hb,M,r,u,hr,hu,h₁,h₂⟩ := (pair_witness_iff e L (coordLine (p ≫ f)) d
      (e.patch j) b c).mpr ⟨R,U,hi,hs,hr',hu'⟩
    exact ⟨inferInstance,inferInstance,inferInstance,nc,hd,hb,M,n,m,r,u,b,c,w,hr,hu,h₁,h₂,h₃,code⟩

end
end Q474.Geometry
