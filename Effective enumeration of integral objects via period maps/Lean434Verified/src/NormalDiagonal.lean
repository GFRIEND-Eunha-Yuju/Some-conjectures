import CechAtlas

/-!
# Finite diagonal for the action on a normalization

The atlas relation is finite over `U ×[S] U`. We can instead work over a
scheme `T` when `S ⟶ T` is separated and the two induced maps from `X ×[B] X`
to `T` agree. Both an absolutely separated `S` and a chart over `B ⟶ S`
are special cases. The graph argument uses only separation of `b`, with
no finiteness hypothesis on `(b,a)` and no groupoid laws on the action.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Active
noncomputable section
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {S T B X : Scheme.{u}} (D : Atlas S) (a : X ⟶ D.U) (b : X ⟶ B)

/-- Change the base of the relation by a separated morphism. The second
factor of this composite is the base change of the closed diagonal. -/
theorem normalRelation_finite (i : S ⟶ T) [IsSeparated i] :
    IsFinite (pullback.lift D.s D.t (show D.s ≫ D.p ≫ i = D.t ≫ D.p ≫ i by
      rw [← Category.assoc, D.over, Category.assoc])) := by
  have e : pullback.lift D.s D.t (show D.s ≫ D.p ≫ i = D.t ≫ D.p ≫ i by
      rw [← Category.assoc, D.over, Category.assoc]) =
      pullback.lift D.s D.t D.over ≫ pullback.mapDesc D.p D.p i := by
    apply pullback.hom_ext <;> simp [pullback.mapDesc]
  rw [e]
  infer_instance

/-- Pull back the finite relation to `X ×[B] X`. Forgetting the source
coordinate defines a separated morphism back to `R ×[U] X`. The chosen
backwards action is a section of it, so it cuts out a closed subscheme. -/
theorem normalDiagonal_finite_relative [IsSeparated b]
    (i : S ⟶ T) [IsSeparated i]
    (w : pullback.fst b b ≫ a ≫ D.p ≫ i = pullback.snd b b ≫ a ≫ D.p ≫ i)
    (h : pullback D.t a ⟶ X)
    (hb : h ≫ b = pullback.snd D.t a ≫ b)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s) :
    IsFinite (pullback.lift h (pullback.snd D.t a) hb) := by
  let r : D.R ⟶ pullback (D.p ≫ i) (D.p ≫ i) :=
    pullback.lift D.s D.t (by rw [← Category.assoc, D.over, Category.assoc])
  have hr : IsFinite r := normalRelation_finite D i
  let m : pullback b b ⟶ pullback (D.p ≫ i) (D.p ≫ i) :=
    pullback.lift (pullback.fst b b ≫ a) (pullback.snd b b ≫ a) (by simpa only [Category.assoc])
  let k := pullback.lift h (pullback.snd D.t a) hb
  have eq : pullback.fst D.t a ≫ r = k ≫ m := by
    apply pullback.hom_ext
    · simp only [r, k, m, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, ha]
    · simp only [r, k, m, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        pullback.condition]
  let j := pullback.lift (pullback.fst D.t a) k eq
  have ht : pullback.fst r m ≫ D.t = (pullback.snd r m ≫ pullback.snd b b) ≫ a := by
    have e := pullback.condition_assoc (f := r) (g := m) (pullback.snd (D.p ≫ i) (D.p ≫ i))
    simpa only [r, m, Category.assoc, pullback.lift_snd] using e
  let g := pullback.lift (pullback.fst r m) (pullback.snd r m ≫ pullback.snd b b) ht
  have cg : IsSeparated (g ≫ pullback.snd D.t a) := by
    rw [show g ≫ pullback.snd D.t a = _ from pullback.lift_snd ..]
    infer_instance
  have sg : IsSeparated g := IsSeparated.of_comp g (pullback.snd D.t a)
  have sec : j ≫ g = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [j, g, k]
  have cj : IsClosedImmersion (j ≫ g) := by rw [sec]; infer_instance
  have hj : IsClosedImmersion j := IsClosedImmersion.of_comp j g
  have hk : j ≫ pullback.snd r m = k := pullback.lift_snd ..
  change IsFinite k
  rw [← hk]
  infer_instance

/-- Separated base, in particular any affine arithmetic base. -/
theorem normalDiagonal_finite [S.IsSeparated] [IsSeparated b]
    (h : pullback D.t a ⟶ X)
    (hb : h ≫ b = pullback.snd D.t a ≫ b)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s) :
    IsFinite (pullback.lift h (pullback.snd D.t a) hb) :=
  normalDiagonal_finite_relative D a b (terminal.from S) (terminal.hom_ext _ _) h hb ha

/-- Agreement on the overlap suffices even for a nonseparated base. -/
theorem normalDiagonal_finite_of_overlap [IsSeparated b]
    (w : pullback.fst b b ≫ a ≫ D.p = pullback.snd b b ≫ a ≫ D.p)
    (h : pullback D.t a ⟶ X)
    (hb : h ≫ b = pullback.snd D.t a ≫ b)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s) :
    IsFinite (pullback.lift h (pullback.snd D.t a) hb) :=
  normalDiagonal_finite_relative D a b (𝟙 S) (by simpa only [Category.comp_id] using w) h hb ha

/-- A chart over a fixed map `B ⟶ S` automatically satisfies the overlap test. -/
theorem normalDiagonal_finite_of_over [IsSeparated b] (q : B ⟶ S) (w : a ≫ D.p = b ≫ q)
    (h : pullback D.t a ⟶ X)
    (hb : h ≫ b = pullback.snd D.t a ≫ b)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s) :
    IsFinite (pullback.lift h (pullback.snd D.t a) hb) := by
  apply normalDiagonal_finite_of_overlap D a b _ h hb ha
  rw [w, pullback.condition_assoc]

#print axioms normalRelation_finite
#print axioms normalDiagonal_finite_relative
#print axioms normalDiagonal_finite
#print axioms normalDiagonal_finite_of_overlap
#print axioms normalDiagonal_finite_of_over

end
end Positive.Active
