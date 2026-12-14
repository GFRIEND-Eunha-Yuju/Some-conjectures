import Q474.Geometry.AssemblySemi
import Q474.Geometry.AssemblyValid
import Q474.Geometry.StandardNonempty
import Q474.Geometry.QueryDescent

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 3000

abbrev HeightCert :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (rel : List Rational.Code)
    (X Y : SchFT K) (p : Y ⟶ X) (s : Shape) (f : X ⟶ target s (base (Sp K))),
    IsClosedImmersion f.hom → Y.X.IdealSheafData →
    ∀ (t : Shape) (g : Y ⟶ target t (base (Sp K))),
    IsClosedImmersion g.hom → Fin t.n → ℕ → HeightCode → HeightCode → Prop

def HeightSemi (L : HeightCert) : Prop :=
  Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
    INPUT (a : K) (rel : List Rational.Code),
    ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
      (_ : _root_.IsIntegral ℤ a) (_ : Rational.Relation a rel),
    ESCH K X Y, INPUT (p : Y ⟶ X) (s : Shape) (f : X ⟶ target s (base (Sp K)))
      (J : Y.X.IdealSheafData),
    ALL (_ : AlgebraicGeometry.IsIntegral X.X) (_ : AlgebraicGeometry.IsIntegral Y.X)
      (_ : Smooth Y.π) (_ : IsProjective Y.π) (hf : IsClosedImmersion f.hom)
      (_ : (J.support : Set Y.X) = p.hom ⁻¹' (embeddingOpen (shapeEmbedding f hf) : Set X.X)ᶜ),
    INPUT (t : Shape) (g : Y ⟶ target t (base (Sp K))) (j : Fin t.n)
      (d : ℕ) (h v : HeightCode),
    ALL (hg : IsClosedImmersion g.hom)
      (_ : (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty),
    semi (L K a rel X Y p s f hf J t g hg j d h v))

def heightQuery (L : HeightCert) : QueryCertificate :=
  fun K _ _ a rel X Y p s f hf J i z =>
    ∃ (t : Shape) (g : Y ⟶ target t (base (Sp K))) (j : Fin t.n)
      (d : ℕ) (h v : HeightCode) (hg : IsClosedImmersion g.hom),
      (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty ∧
      L K a rel X Y p s f hf J t g hg j d h v ∧
      assemblyEquations a rel f p g i j J d h v z

set_option maxHeartbeats 3000000 in
theorem heightQuery_semi (L : HeightCert) (test : HeightSemi L) : QuerySemi (heightQuery L) := by
  unfold HeightSemi at test
  unfold QuerySemi
  eff_intro' K a rel hgen ha hr X Y p s f J i hx hy hs hp hf he z
  eff_have checks : INPUT (t : Shape) (g : Y ⟶ target t (base (Sp K))) (j : Fin t.n)
      (d : ℕ) (h v : HeightCode),
      semi (∃ hg : IsClosedImmersion g.hom,
        (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty ∧
        L K a rel X Y p s f hf J t g hg j d h v ∧
        assemblyEquations a rel f p g i j J d h v z)
  · eff_intro' t g j d h v
    eff_apply can_semi_exists_proof
    · eff
    eff_intro hg
    eff_apply can_semi_and
    · eff_apply semi_standard_nonempty K a rel hgen ha hr Y t g j hy hg <;> eff
    eff_intro hn
    eff_apply can_semi_and
    · eff_apply test K a rel hgen ha hr X Y p s f J hx hy hs hp hf he t g j d h v hg hn <;> eff
    eff_intro _
    eff_apply semi_assemblyEquations K a rel X Y s t f p g i j J d h v z hf hg <;> eff
  unfold heightQuery
  eff

end
end Q474.Geometry
