import Q474.Geometry.FiniteHeightData
import Q474.PullError

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Arith
open Q474.Decision Q474.Decision.FieldCode
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] IsProjective.isProper
variable {K : Type} [Field K] {X Y : SchFT K} {s t : Shape}

def errorCode (a : K) (f : Y ⟶ target s (base (Sp K))) (P : Patch Y.π)
    (v : HeightCode) : Prop :=
  ∃ (w : Fin s.n → MvPolynomial (Fin P.n) K) (ps qs : List Poly),
    PolynomialTuple P (fun i => (coordMap f).rawMap (PSpace.X (s.enum.symm i))) w ∧
    ps.map (fun p => p.val a P.n) = List.ofFn w ∧
    qs.map (fun p => p.val a P.n) = List.ofFn (fun _ : Fin 1 => (1 : MvPolynomial (Fin P.n) K)) ∧
    v = (Recipe.literal [] ps,Recipe.literal [] qs)

theorem error_generates (f : Y ⟶ target s (base (Sp K))) :
    (coordLine f).Generates (fun i => (coordMap f).rawMap (PSpace.X (s.enum.symm i))) := by
  refine ⟨fun i => (PSpace.generates_pull_X (coordMap f)).reg _,?_⟩
  intro y
  obtain ⟨i,hi⟩ := (PSpace.generates_pull_X (coordMap f)).exists_isUnit y
  exact ⟨s.enum i,by simpa only [Equiv.symm_apply_apply] using hi⟩

theorem error_big [IsIntegral X.X] [IsIntegral Y.X] [IsProjective X.π] [IsProjective Y.π]
    (q : Y ⟶ X) (hq : OAI.NumberTheory.Vojta.Geometry.Birat q.hom)
    (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom) :
    OAI.NumberTheory.Vojta.Geometry.Big (coordLine (q ≫ f)) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  have := quasiSeparatedSpace_of_quasiSeparated X.π
  have : IsSeparated (q.hom ≫ X.π) := by rw [q.over]; infer_instance
  have := IsSeparated.of_comp q.hom X.π
  let e := shapeEmbedding f hf
  have ht : (e.j.lineMap (PSpace.O1 e.ι)).IsVeryAmple X.π := by
    have := e.closed
    exact ⟨e.ι,Finite.of_equiv _ e.index,e.j,inferInstance,.refl _⟩
  have he : coordMap (q ≫ f) = q.hom ≫ e.j := Category.assoc _ _ _
  unfold coordLine
  rw [he,Scheme.Hom.comp_lineMap]
  exact ht.isRelAmple.isAmple.big.pull_birat hq

theorem error_big_target [IsIntegral Y.X] [IsProjective Y.π]
    (f : Y ⟶ target s (base (Sp K))) (hf : OAI.NumberTheory.Vojta.Geometry.Birat f.hom) :
    OAI.NumberTheory.Vojta.Geometry.Big (coordLine f) := by
  obtain ⟨i,_⟩ := PSpace.exists_inChart ((coordMap f).pt Y.X.ptFn)
  letI : Nonempty s.I := ⟨i⟩
  have hp : IsSeparated (f.hom ≫ (target s (base (Sp K))).π) := by
    rw [f.over]
    infer_instance
  have := IsSeparated.of_comp f.hom (target s (base (Sp K))).π
  have ht := (PSpace.isVeryAmple_relO1 s.I (Sp K)).isRelAmple.isAmple
  have := ht.compactSpace
  have := quasiSeparatedSpace_of_quasiSeparated
    (prod.fst : Sp K ⨯ PSpace s.I ⟶ Sp K)
  unfold coordLine coordMap
  rw [← PSpace.lineMap_relO1]
  exact ht.big.pull_birat hf

variable [NumberField K]

theorem errorCode_exists (a : K) (rel : List Rational.Code)
    (ha : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (hr : Rational.Relation a rel)
    (f : Y ⟶ target s (base (Sp K))) (P : Patch Y.π)
    (hw : ∃ w, PolynomialTuple P (fun i => (coordMap f).rawMap (PSpace.X (s.enum.symm i))) w) :
    ∃ v, errorCode a f P v := by
  obtain ⟨w,hw⟩ := hw
  obtain ⟨ps,hps⟩ := list_poly_exists ha hr (List.ofFn w)
  obtain ⟨qs,hqs⟩ := list_poly_exists ha hr
    (List.ofFn (fun _ : Fin 1 => (1 : MvPolynomial (Fin P.n) K)))
  exact ⟨_,w,ps,qs,hw,hps,hqs,rfl⟩

set_option maxHeartbeats 2000000 in
theorem errorCode_sound [IsIntegral Y.X] [IsProjective Y.π]
    (a : K) (f : Y ⟶ target s (base (Sp K))) (P : Patch Y.π) (v : HeightCode)
    (hb : OAI.NumberTheory.Vojta.Geometry.Big (coordLine f)) (hc : errorCode a f P v) :
    ∃ (A : Y.X.Modules) (G : Presentation A), IsLine A ∧ Big Y.π A ∧
      G.Realizes (𝟙 Y.X) P a v ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Y.X.pt F),
        G.height y = projectiveHeight (fun i => y.eval ((coordMap f).rawMap (PSpace.X i))) := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  obtain ⟨w,ps,qs,hw,hps,hqs,rfl⟩ := hc
  have rep := represents_sheaf (coordLine f)
  have ht : (coordLine f * 1).Generates
      (fun i => (coordMap f).rawMap (PSpace.X (s.enum.symm i))) := by
    rw [mul_one]
    exact error_generates f
  have hs : (1 : Y.X.Line).Generates (fun _ : Fin 1 => (1 : Y.X.Raw)) :=
    ⟨fun _ => reg_one _,fun _ => ⟨0,isUnit_one⟩⟩
  have ht' : PolynomialTuple P (fun _ : Fin 1 => (1 : Y.X.Raw))
      (fun _ : Fin 1 => (1 : MvPolynomial (Fin P.n) K)) := by
    intro F _ _ x _ _
    exact ⟨1,fun i => by simp⟩
  obtain ⟨G,hG,he⟩ := ordered_recipe (𝟙 Y.X) P a rep _ _ ht hs ps qs
    (hw.encode a ps hps) (ht'.encode a qs hqs)
  refine ⟨_,G,rep.line,(rep.big_iff Y.π).mpr hb,hG,?_⟩
  intro F _ _ y
  rw [he F y,projectiveHeight_const,sub_zero]
  rw [projectiveHeight_eq (Set.finite_range _),projectiveHeight_eq (Set.finite_range _)]
  exact congrArg (fun z : ℝ => z / Module.finrank ℚ F)
    (Height.logHeight_comp_equiv s.enum.symm (fun i => y.eval ((coordMap f).rawMap (PSpace.X i))))

end
end Q474.Geometry
