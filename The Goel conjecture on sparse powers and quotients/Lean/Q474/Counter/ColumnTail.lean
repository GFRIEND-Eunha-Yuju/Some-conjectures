import Q474.Counter.ColumnsLift
import Q474.Counter.AtlasDoubleTail
import Q474.Counter.TorusContacts

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 7500000 in
theorem effective_column_tail (hnz : EffectiveTorusNonzero) :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ ESCH K U Y,
      INPUT (a : K) (rel : List Rational.Code) (w : α → K) (n : ℕ)
        (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (k m : ℕ),
      ALL (r : (Bool × Option α) ≃ Fin k) (b : Option (Option α) ≃ Fin m),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ getE (fun i => b.symm i) ⟶ₑ
      INPUT (q : Y ⟶ target (orbitShape b) (base (Sp K)))
        (t : U ⟶ (orbitAP K r).obj) (j : U ⟶ Y)
        (s : Shape) (g : Y ⟶ target s (base (Sp K))) (o : Fin s.n)
        (f : U ⟶ (standardAP K s o).obj) (I J : Y.X.IdealSheafData)
        (l d a₁ a₂ a₃ a₄ : ℕ) (R : Fin a₁ → MvPolynomial (Fin s.n) K)
        (S : Fin a₂ → MvPolynomial (Fin s.n) K) (V : Fin a₃ → MvPolynomial (Fin s.n) K)
        (W : Fin a₄ → MvPolynomial (Fin s.n) K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (hw : ∀ i, w i ≠ 0)
        (_ : ∀ z : α → ℤ, z ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, w i ^ z i) ^ m))
        (_ : ∀ i, p i ≠ 0) (_ : 0 < d)
        (e : Sp (AddMonoidAlgebra K (Option α → ℤ)) ⟶ (target (orbitShape b) (base (Sp K))).X)
        (he : e ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
        (_ : PSpace.HasCoords (e ≫ prod.snd) (fun i : Option (Option α) =>
          i.elim 1 (fun z => (stratumUnits (𝟙 (Sp (AddMonoidAlgebra K (Option α → ℤ)))) z).val)))
        [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (_ : OAI.NumberTheory.Vojta.Geometry.Birat q.hom) (_ : IsOpenImmersion t.hom) (_ : IsOpenImmersion j.hom)
        (_ : Nonempty U.X) (_ : j.hom ≫ q.hom = (t.hom ≫ (orbitIso K r).hom) ≫ e)
        (_ : j ≫ g = f ≫ standardMap K s o)
        (_ : HasNormalCrossings I) (_ : HasNormalCrossings J)
        (_ : LabelSupport e q I.support 1 ∧ LabelSupport e q J.support (∏ i, p i))
        (hg : IsClosedImmersion g.hom) (_ : (((shapeEmbedding g hg).patch o).U : Set Y.X).Nonempty)
        (_ : lineTuple I ((shapeEmbedding g hg).patch o) R S)
        (_ : lineTuple J ((shapeEmbedding g hg).patch o) V W)
        (_ : ∃ z, PolynomialTuple ((shapeEmbedding g hg).patch o)
          (fun i => (coordMap q).rawMap (PSpace.X ((orbitShape b).enum.symm i))) z)
        (_ : columnAC (orbitAP K r) (standardAP K s o) t f l R S V W (supportColumns r p)),
      FIND z : ℕ × ℕ × ℕ, 0 < z.1 ∧ PatchTailExists w hw p l d z.1 z.2.1 z.2.2) := by
  have openCut := effective_open_orbit hnz
  have factorCut := effective_torus_factor_cut hnz
  eff_intro' α K U Y a rel w n p k m r b q t j s g o f I J l d a₁ a₂ a₃ a₄ R S V W
    hgen ha hr hw hind hp hd e he hφ hb ht hj hu hc eq nc₁ nc₂ hs hg ho hI hJ hq test
  eff_have : getE (orbitShape b)
  · eff_apply orbitShape_data α m b <;> eff
  eff_obtain H hH := effective_atlas_height_codes K Y a rel (orbitShape b) q s g o I J
    a₁ a₂ a₃ a₄ R S V W hg nc₁ nc₂ hgen hr hI hJ hb hq
  all_goals try eff
  obtain ⟨⟨H₁,hH₁,h1⟩,⟨H₂,hH₂,h2⟩,A,G,line,big,hGG,hG⟩ := hH
  obtain ⟨hA,hD⟩ := (labelSupport_pair e q I.support J.support p).mp hs
  eff_obtain u h := effective_torus_contacts α K Y a rel n p k m r b q s g I s g J
    hgen ha hr e he hφ hg hg hA hD
  all_goals try eff
  obtain ⟨hP,first,second,hf,hsecond,hE,_,hfst,hsnd,data⟩ := h
  rw [hf] at hE hfst
  rw [hsecond] at hsnd
  eff_obtain v hv := effective_atlas_double_tail rel u.2.1.1 o.val H.1 H.2.1 H.2.2
    u.2.1.2 u.2.2.2 d l K Y I J nc₁ nc₂ A line big H₁ H₂ G first second
    (shapeEmbedding g hg) o rfl ho hd a hgen hr hE hH₁ hH₂ hGG (hfst o) (hsnd o)
    α n k u.1 w hw p _ r e he q hs data
  all_goals try eff
  eff_obtain B hB := openCut α K U Y k r t j ⊤ s g o a rel v w ht hj hu
    Set.univ_nonempty hg hv.2.1 hgen ha hr hw hind
  all_goals try eff
  eff_obtain B' hB' := factorCut α K a rel w n p B hgen ha hr hw hind hp
  all_goals try eff
  eff_use (u.1,v.2.2,B')
  · eff
  exact ⟨hP,hv.2.2 B' hB'.2 (columns_lift r t j b e hφ q hc p hp g hg o f eq R S V W test
    a I J H₁ H₂ G hG h1 h2 v w hw B B' hB hB'.1)⟩

end
end Q474.Counter
