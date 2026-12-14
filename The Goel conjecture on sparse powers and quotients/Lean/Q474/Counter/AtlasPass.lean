import Q474.Counter.AtlasCode
import Q474.Geometry.IdealNonzero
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


set_option maxHeartbeats 5500000 in
theorem semi_atlasPass :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ ESCH K U Y,
      INPUT (a : K) (rel : List Rational.Code) (k m : ℕ),
      ALL (r : (Bool × Option α) ≃ Fin k) (b : Option (Option α) ≃ Fin m),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ getE (fun i => b.symm i) ⟶ₑ
      INPUT (n : ℕ) (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (j : U ⟶ Y)
        (z : AtlasCode U Y r b),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (e : Sp (AddMonoidAlgebra K (Option α → ℤ)) ⟶ (target (orbitShape b) (base (Sp K))).X)
        (he : e ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
        (_ : PSpace.HasCoords (e ≫ prod.snd) (fun i : Option (Option α) =>
          i.elim 1 (fun z => (stratumUnits (𝟙 (Sp (AddMonoidAlgebra K (Option α → ℤ)))) z).val))),
      semi (atlasPass r b e he p j z)) := by
  eff_intro' α K U Y a rel k m r b n p j z hgen ha hr e he hφ
  eff_have : getE (orbitShape b)
  · eff_apply orbitShape_data α m b <;> eff
  eff_have : getE (orbitAP K r)
  · eff_apply orbitAP_data K α k r <;> eff
  eff_have : getE (orbitInclusion r e he)
  · eff_apply orbitInclusion_data K α k m r b e he hφ <;> eff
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
  unfold atlasPass
  dsimp only
  eff_apply can_semi_and
  · eff_semi_via (((⊤ : U.X.Opens) : Set U.X).Nonempty)
    · rw [open_nonempty_iff_surjective U]
      eff
    · exact ⟨fun ⟨x,_⟩ => ⟨x⟩,fun ⟨x⟩ => ⟨x,Set.mem_univ x⟩⟩
  eff_intro _
  eff_apply can_semi_and
  · eff
  eff_intro _
  eff_apply can_semi_and
  · eff
  eff_intro _
  eff_apply can_semi_and
  · eff
  eff_intro _
  eff_apply can_semi_and
  · eff
  eff_intro _
  eff_apply can_semi_and
  · eff_apply semi_graphTuple K a rel hgen ha hr Y (orbitShape b) q s g o I J
      R.1 S.1 V.1 W.1 R.2 S.2 V.2 W.2 <;> eff
  eff_intro _
  eff_apply can_semi_and
  · eff_apply semi_torus_boundaries α K Y k m r b q I J n p e he hφ <;> eff
  eff_intro _
  eff_apply semi_support_columns α K U k n r (standardAP K s o) t f l R.1 S.1 V.1 W.1
    R.2 S.2 V.2 W.2 p <;> eff

end
end Q474.Counter
