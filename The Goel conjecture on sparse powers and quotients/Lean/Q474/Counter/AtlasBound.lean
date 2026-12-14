import Q474.Counter.AtlasCode
import Q474.Counter.AtlasBirat
import Q474.Counter.AtlasExists
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data
set_option synthInstance.maxSize 6000
variable {K α : Type} [Field K] [Fintype α] {k m n : ℕ}


set_option maxHeartbeats 6500000 in
theorem atlas_bound (hnz : EffectiveTorusNonzero) :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ ESCH K U Y,
      INPUT (a : K) (rel : List Rational.Code) (k m : ℕ),
      ALL (r : (Bool × Option α) ≃ Fin k) (b : Option (Option α) ≃ Fin m),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ getE (fun i => b.symm i) ⟶ₑ
      INPUT (n : ℕ) (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (j : U ⟶ Y)
        (z : AtlasCode U Y r b) (w : α → K) (d : ℕ → ℕ),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (e : Sp (AddMonoidAlgebra K (Option α → ℤ)) ⟶ (target (orbitShape b) (base (Sp K))).X)
        [IsOpenImmersion e]
        (he : e ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
        (_ : PSpace.HasCoords (e ≫ prod.snd) (fun i : Option (Option α) =>
          i.elim 1 (fun z => (stratumUnits (𝟙 (Sp (AddMonoidAlgebra K (Option α → ℤ)))) z).val)))
        (hw : ∀ i, w i ≠ 0)
        (_ : ∀ z : α → ℤ, z ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, w i ^ z i) ^ m))
        (_ : ∀ i, p i ≠ 0) (_ : ∀ l, 0 < d l) (_ : atlasPass r b e he p j z),
      FIND v : ℕ × ℕ × ℕ × ℕ,
        0 < v.2.1 ∧ PatchTailExists w hw p v.1 (d v.1) v.2.1 v.2.2.1 v.2.2.2) := by
  have tail := effective_column_tail hnz
  eff_intro' α K U Y a rel k m r b n p j z w d hgen ha hr e he hφ hw hind hp hd pass
  eff_destruct! z with [s z1]
  eff_destruct! z1 with [o z2]
  eff_destruct! z2 with [q z3]
  eff_destruct! z3 with [t z4]
  eff_destruct! z4 with [g z5]
  eff_destruct! z5 with [f z6]
  eff_destruct! z6 with [I z7]
  eff_destruct! z7 with [J z8]
  eff_destruct! z8 with [l z9]
  eff_destruct! z9 with [R z10]
  eff_destruct! z10 with [S z11]
  eff_destruct! z11 with [V W]
  obtain ⟨hu,ht,hj,hc,eq,⟨hi,hsm,hproj,nc₁,nc₂,hg,ho,hI,hJ,hq⟩,hs,test⟩ := pass
  have hcomm : j.hom ≫ q.hom = (t.hom ≫ (orbitIso K r).hom) ≫ e := by
    rw [Category.assoc]
    exact congrArg SFT.Hom.hom hc
  obtain ⟨hX,_,_⟩ := projective_torus_ambient K (Option α)
  have : IsIntegral (target (orbitShape b) (base (Sp K))).X := hX
  have hb := atlas_birat r j q t e hcomm
  eff_obtain u h := tail α K U Y a rel w n p k m r b q t j s g o f I J l (d l) R.1 S.1 V.1 W.1
    R.2 S.2 V.2 W.2 hgen ha hr hw hind hp (hd l) e he hφ hb ht hj hu hcomm eq nc₁ nc₂ hs
    hg ho hI hJ hq test
  all_goals try eff
  eff_use (l,u)
  · eff
  exact h

end
end Q474.Counter
