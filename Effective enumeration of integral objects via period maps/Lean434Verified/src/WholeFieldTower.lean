import WholeFieldBase
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! # Base change of the full tower in Definition 3.1

There is no finiteness hypothesis on the modification. Its very same projective
coordinates work after base change. Only the top chart is restricted. -/
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
variable {Z Z₀ N V X : Scheme.{0}}

theorem base_change_tower (f : Z ⟶ Z₀) [Flat f] [Surjective f]
    [AlgebraicGeometry.IsNoetherian Z₀] (p : N ⟶ Z₀) {m : ℕ} (c : N ⟶ PSpace (Fin m))
    [hc : IsClosedImmersion (prod.lift p c)] (O : Z₀.Opens) (hd : Dense (O : Set Z₀))
    [IsIso (p ∣_ O)] (q : V ⟶ N) [IsFinite q] [Etale q] [Surjective q]
    (j : X ⟶ V) [IsOpenImmersion j] (hr : Set.range (j ≫ q ≫ p) ⊆ (O : Set Z₀)) :
    ∃ (N' : Scheme.{0}) (p' : N' ⟶ Z) (c' : N' ⟶ PSpace (Fin m))
      (_ : IsClosedImmersion (prod.lift p' c')) (O' : Z.Opens) (_ : Dense (O' : Set Z))
      (_ : IsIso (p' ∣_ O')) (V' : Scheme.{0}) (q' : V' ⟶ N') (_ : IsFinite q')
      (_ : Etale q') (_ : Surjective q') (X' : Scheme.{0}) (j' : X' ⟶ V')
      (_ : IsOpenImmersion j') (_ : Set.range (j' ≫ q' ≫ p') ⊆ (O' : Set Z))
      (w : X' ⟶ X), Surjective w ∧ IsPullback w (j' ≫ q' ≫ p') (j ≫ q ≫ p) f := by
  let u := pullback.snd f p
  let p' := pullback.fst f p
  let v := pullback.fst q u
  let q' := pullback.snd q u
  let w := pullback.fst j v
  let j' := pullback.snd j v
  have sp : IsPullback u p' p f := (IsPullback.of_hasPullback f p).flip
  have sv : IsPullback v q' q u := IsPullback.of_hasPullback q u
  have sw : IsPullback w j' j v := IsPullback.of_hasPullback j v
  have sx := sw.paste_vert (sv.paste_vert sp)
  refine ⟨_, p', u ≫ c, MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_prodLift_of_isPullback sp c) hc, f ⁻¹ᵁ O, dense_open_flat f O hd,
    isIso_pullback_fst_restrict p O f, _, q', by infer_instance, by infer_instance,
    by infer_instance, _, j', by infer_instance, ?_, w, by infer_instance, sx⟩
  rintro _ ⟨x, rfl⟩
  change ((j' ≫ q' ≫ p') ≫ f) x ∈ (O : Set Z₀)
  rw [← sx.w]
  exact hr ⟨w x, rfl⟩

#print axioms base_change_tower
end
end Positive.Whole
