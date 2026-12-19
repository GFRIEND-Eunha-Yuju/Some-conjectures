import TestStrict46Ambient
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.PathGeneration Positive.Resolved Positive.Whole
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46
variable {B : Atlas (Sp ℂ)} {X Y T : Scheme.{0}}

section VanKampen
variable {P Q H : Scheme.{0}} {a : X ⟶ B.U} {π : X ⟶ Sp ℂ} {b : Y ⟶ B.U} {ρ : Y ⟶ Sp ℂ}
  {d : T ⟶ B.U} {σ : T ⟶ Sp ℂ} {A : AtlasAction B a π} {C : AtlasAction B b ρ} {D : AtlasAction B d σ}

private theorem splitCofan {i : P ⟶ H} {j : Q ⟶ H} {p : P ⟶ X} {q : Q ⟶ Y} {u : H ⟶ X ⨿ Y}
    (hi : IsPullback i p u coprod.inl) (hj : IsPullback j q u coprod.inr) :
    Nonempty (IsColimit (BinaryCofan.mk i j)) :=
  ((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ (coprodIsCoprod X Y))
    (BinaryCofan.mk i j) p q u hi.w.symm hj.w.symm).mpr ⟨hi,hj⟩

abbrev second (D : AtlasAction B d σ) := pullback.lift (pullback.fst B.t d) D.act D.source.symm

private theorem otherSquare {i : X ⟶ T} (hi : A.Equivariant D i) (ha : Both A) :
    IsPullback (actionPullbackMap B.t d i hi.anchor ≫ second D) A.act (pullback.snd B.s d) i := by
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback B.s d)
  · rw [Category.assoc,pullback.lift_fst,actionPullbackMap_fst,hi.anchor]
    exact ha
  · rw [Category.assoc,pullback.lift_snd]
    exact (hi A.universal_carries).choose_spec

/-- The second pullback is a coproduct, too. Unlike using inverses in an
abstract groupoid, this also works for the weak `Atlas` input. -/
theorem both_glue {z : X ⨿ Y ⟶ B.U} {τ : X ⨿ Y ⟶ Sp ℂ} {G : AtlasAction B z τ}
    (hi : A.Equivariant G coprod.inl) (hj : C.Equivariant G coprod.inr)
    (ha : Both A) (hc : Both C) : Both G := by
  let i := actionPullbackMap B.t z coprod.inl hi.anchor
  let j := actionPullbackMap B.t z coprod.inr hj.anchor
  have hi' := actionPullbackMap_square B.t z coprod.inl hi.anchor
  have hj' := actionPullbackMap_square B.t z coprod.inr hj.anchor
  obtain ⟨l⟩ := splitCofan hi' hj'
  obtain ⟨r⟩ := splitCofan (otherSquare hi ha) (otherSquare hj hc)
  let e := l.coconePointUniqueUpToIso r
  have eq : e.hom = second G := by
    apply BinaryCofan.IsColimit.hom_ext l
    · exact l.comp_coconePointUniqueUpToIso_hom r ⟨.left⟩
    · exact l.comp_coconePointUniqueUpToIso_hom r ⟨.right⟩
  exact IsPullback.of_iso_pullback ⟨G.source.symm⟩ e
    (by rw [eq,pullback.lift_fst]) (by rw [eq,pullback.lift_snd])
end VanKampen

/-- The action on the identity summand needs no inverse or cocycle axiom
on the base: its value must be the source of the supplied arrow. -/
def trivialAction (I : ComplexAtlas B) : AtlasAction B (𝟙 B.U) I.obj.π where
  act := pullback.fst B.t (𝟙 B.U) ≫ B.s
  source := Category.comp_id _
  «over» := by rw [Category.assoc,I.compat,← Category.assoc,pullback.condition,Category.comp_id]
  unit x := ⟨by simp, by rw [pullback.lift_fst_assoc]; simp⟩
  cocycle := by
    intro P r s x y z w h k
    obtain ⟨e,_⟩ := h
    obtain ⟨u,rfl⟩ := k
    exact ⟨(B.join_t r s w).trans e,by rw [pullback.lift_fst_assoc,pullback.lift_fst_assoc,B.join_s]⟩

theorem trivialBoth (I : ComplexAtlas B) : Both (trivialAction I) := by
  exact .of_horiz_isIso ⟨(trivialAction I).source.symm⟩

open Frame44
variable {I : ComplexAtlas B} (S : Split I)
local instance zero_op : IsOpenImmersion S.zeroInc.hom := inferInstanceAs (IsOpenImmersion S.zero.ι)

abbrev zeroAction := ambient I S.zeroInc (zero_sat S)
  (trivialAction (RestrictedAtlas.complex I S.zeroInc (zero_sat S)))

theorem zeroBoth : Both (zeroAction S) := ambientBoth _ _ _ _ (trivialBoth _)

abbrev entire (a : X ⟶ S.atlas.U) := coprod.desc (a ≫ S.e.hom) S.zeroInc.hom
abbrev structureMap (π : X ⟶ Sp ℂ) := coprod.desc π (S.zero.ι ≫ I.obj.π)

variable {a : X ⟶ S.atlas.U} {π : X ⟶ Sp ℂ} (A : AtlasAction S.atlas a π)

/-- Attach the identity on the zero-dimensional summand; the atlas acting
on this coproduct is the original one, not a resolution of its arrows. -/
theorem attachZero (ha : Both A) :
    ∃ G : AtlasAction B (entire S a) (structureMap S π), Both G ∧
      (ambient I S.e S.sat A).Equivariant G coprod.inl ∧
      (zeroAction S).Equivariant G coprod.inr := by
  obtain ⟨G,h,k⟩ := AtlasAction.glue (ambient I S.e S.sat A) (zeroAction S)
    (entire S a) (structureMap S π) coprod.inl coprod.inr (isCompl_range_inl_inr _ _)
    (coprod.inl_desc ..) (by rw [Category.id_comp]; exact coprod.inr_desc ..)
    (coprod.inl_desc ..) (coprod.inr_desc ..)
  exact ⟨G,both_glue h k (ambientBoth _ _ _ _ ha) (zeroBoth S),h,k⟩

/-- The cover is equivariant over this *same* glued modification, so one
modification action can be used simultaneously for all finite quotients. -/
theorem attachCover {G : AtlasAction B (entire S a) (structureMap S π)}
    (h : (ambient I S.e S.sat A).Equivariant G coprod.inl)
    (k : (zeroAction S).Equivariant G coprod.inr)
    {q : Y ⟶ X} {ρ : Y ⟶ Sp ℂ} (D : AtlasAction S.atlas (q ≫ a) ρ)
    (hd : Both D) (eq : D.Equivariant A q) :
    ∃ L : AtlasAction B (coprod.map q (𝟙 S.zero.toScheme) ≫ entire S a) (structureMap S ρ),
      Both L ∧ L.Equivariant G (coprod.map q (𝟙 S.zero.toScheme)) ∧
      (ambient I S.e S.sat D).Equivariant L coprod.inl ∧ (zeroAction S).Equivariant L coprod.inr := by
  let Q := coprod.map q (𝟙 S.zero.toScheme)
  have l : coprod.inl ≫ Q ≫ entire S a = (q ≫ a) ≫ S.e.hom := by simp [Q,entire]
  have r : coprod.inr ≫ Q ≫ entire S a = 𝟙 _ ≫ S.zeroInc.hom := by simp [Q,entire]
  obtain ⟨L,u,v⟩ := AtlasAction.glue (ambient I S.e S.sat D) (zeroAction S)
    (Q ≫ entire S a) (structureMap S ρ) coprod.inl coprod.inr (isCompl_range_inl_inr _ _) l r
    (coprod.inl_desc ..) (coprod.inr_desc ..)
  refine ⟨L,both_glue u v (ambientBoth _ _ _ _ hd) (zeroBoth S),?_,u,v⟩
  apply AtlasAction.equivariant_glue (isCompl_range_inl_inr _ _) u v rfl
  · rw [coprod.inl_map]
    intro P r x y t
    simpa only [Category.assoc] using h (ambientEquivariant I S.e S.sat D A eq t)
  · rw [coprod.inr_map,Category.id_comp (coprod.inr : S.zero.toScheme ⟶ X ⨿ S.zero.toScheme)]; exact k
end Positive.TheoremSix.Isolated.Strict46
