import NormalActionLaws
import WholeAtlasAction

/-! # Descent of the normalization action over an arbitrary base -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Positive.Active

namespace Positive.Whole

variable {S B X Y : Scheme.{0}} {D : Atlas S}

section Coordinates

variable (O : X.Opens) [QuasiCompact O.ι] [AlgebraicGeometry.IsReduced O.ι.normalization]
  (a : X ⟶ D.U) (π : X ⟶ B) [Mono (prod.lift π a)]

local notation "N" => O.ι.normalization
local notation "q" => O.ι.fromNormalization
local notation "n" => q ≫ a
local notation "T" => pullback.snd D.t n

/-- Keep the given coordinate lift as the action morphism. The two action laws
on arbitrary test schemes are pullbacks of the laws on the universal arrows. -/
def normAtlasAction (h : pullback D.t n ⟶ N) (hπ : h ≫ q ≫ π = T ≫ q ≫ π)
    (hs : h ≫ q ≫ a = pullback.fst D.t n ≫ D.s) : AtlasAction D n (q ≫ π) where
  act := h
  source := hs
  «over» := hπ
  unit := by
    intro P x
    have e : (x ≫ n ≫ D.unit) ≫ D.t = x ≫ n := by simp
    refine ⟨e, ?_⟩
    have lift_unit : pullback.lift (x ≫ n ≫ D.unit) x e = x ≫ NormAction.unit D n := by
      apply pullback.hom_ext <;> rw [Category.assoc x (NormAction.unit D n)] <;>
        simp only [NormAction.unit, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
    rw [lift_unit, Category.assoc, norm_action_unit O π D a h hπ hs, Category.comp_id]
  cocycle := by
    intro P r s x y z e hxy hyz
    obtain ⟨es, hy⟩ := hxy
    obtain ⟨er, hz⟩ := hyz
    let u := pullback.lift r y er
    let v := pullback.lift s x es
    have huv : u ≫ T = v ≫ h := (pullback.lift_snd r y er).trans hy.symm
    let p := pullback.lift u v huv
    have ej : D.join r s e ≫ D.t = x ≫ n := (D.join_t r s e).trans es
    refine ⟨ej, ?_⟩
    have lift_join : pullback.lift (D.join r s e) x ej = p ≫ NormAction.multiply D n h hs := by
      apply pullback.hom_ext
      · simp only [p, u, v, NormAction.multiply, Category.assoc, pullback.lift_fst,
          D.pre_join, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      · simp only [p, v, NormAction.multiply, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
    rw [lift_join, Category.assoc, norm_action_comp O π D a h hπ hs]
    exact (pullback.lift_fst_assoc u v huv h).trans hz

end Coordinates

namespace AtlasAction

variable {a : X ⟶ D.U} {π : X ⟶ B} (A : AtlasAction D a π) [Mono (prod.lift π a)]

/-- The two action coordinates determine the image on the original node.
Only the graph on the target node needs to be monic. -/
theorem equivariant_of_mono (q : Y ⟶ X) (C : AtlasAction D (q ≫ a) (q ≫ π)) :
    C.Equivariant A q := by
  intro P r x y hc
  obtain ⟨et, es, eb⟩ := C.ends hc
  have e : r ≫ D.t = (x ≫ q) ≫ a := by rw [Category.assoc, et]
  refine ⟨e, ?_⟩
  apply (cancel_mono (prod.lift π a)).mp
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, A.over, pullback.lift_snd_assoc, eb]
  · simp only [Category.assoc, prod.lift_snd, A.source, pullback.lift_fst_assoc, es]

/-- Normalize the node relative to an open with a coordinate action. The
projection is equivariant for the resulting action and the specified one. -/
theorem normalization (O : X.Opens) [QuasiCompact O.ι]
    [AlgebraicGeometry.IsReduced O.ι.normalization]
    (ho : HasAction D (O.ι ≫ a) (O.ι ≫ π)) :
    ∃ C : AtlasAction D (O.ι.fromNormalization ≫ a) (O.ι.fromNormalization ≫ π),
      C.Equivariant A O.ι.fromNormalization := by
  obtain ⟨h, hπ, hs⟩ := norm_action a π O.ι ⟨A.act, A.over, A.source⟩ ho
  let C := normAtlasAction O a π h hπ hs
  exact ⟨C, A.equivariant_of_mono O.ι.fromNormalization C⟩

end AtlasAction

#print axioms normAtlasAction
#print axioms AtlasAction.equivariant_of_mono
#print axioms AtlasAction.normalization

end Positive.Whole
