import WholeFieldTower
import GaloisMatchCover

/-! # §3: from a common number field to the search certificate

We take the atlas of the node over `F` and its actual geometric base change.
No projective model, étale algebra, chart or arrow lift over the algebraic
closure is assumed. The dominant map is composed with the surjection from the
base changed chart, not with a section of this surjection. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open scoped TensorProduct
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  {Z Z₀ N V X Y : Scheme.{0}} {ι : Z ⟶ Sp (qbar ⊗[ℤ] U)}

omit [NumberField K] in
/-- Use only the part of the descent data visible on the open and its arrows.
In particular no uniqueness or freeness of the action on the open is needed. -/
theorem certificate_of_field {F : IntermediateField ℚ ℂ} [hF : NumberField F] (hKF : K ≤ F)
    [AlgebraicGeometry.IsNoetherian Z₀] (z : Z₀ ⟶ Sp F) (α : Z₀ ⟶ D.U) (f : Z ⟶ Z₀)
    (sq : IsPullback f (ι ≫ scalarProjection U) z
      (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom))
    (hα : f ≫ α = ι ≫ chartProjection T)
    (p : N ⟶ Z₀) {m : ℕ} (hm : 0 < m) (c : N ⟶ PSpace (Fin m))
    [IsClosedImmersion (prod.lift p c)] (O : Z₀.Opens) (hd : Dense (O : Set Z₀))
    [IsIso (p ∣_ O)] (q : V ⟶ N) [IsFinite q] [Etale q] [Surjective q]
    (j : X ⟶ V) [IsOpenImmersion j] (hr : Set.range (j ≫ q ≫ p) ⊆ (O : Set Z₀))
    (ρ : Y ⟶ Sp F) [hsm : Smooth ρ] [hY : IsIntegral Y] [hgi : GeometricallyIrreducible ρ]
    (e : ProjectiveEmbedding ρ) (hdim : 0 < topologicalKrullDim Y) (hsec : HasSection ρ)
    (g : X ⟶ Y) [IsDominant g] (hbase : g ≫ ρ = (j ≫ q ≫ p) ≫ z)
    (a : X ⟶ D.U) (ha : a = (j ≫ q ≫ p) ≫ α) (h : pullback D.t a ⟶ X)
    (hs : h ≫ a = pullback.fst D.t a ≫ D.s) (hg : h ≫ g = pullback.snd D.t a ≫ g) :
    Certificate T ι := by
  obtain ⟨_,hsur,hflat⟩ := field_fpqc (IntermediateField.inclusion (nf_le_qbar F)).toRingHom
  have : Surjective f := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hsur
  have : Flat f := MorphismProperty.of_isPullback (P := @Flat) sq.flip hflat
  obtain ⟨N',p',c',hc',O',hd',hi',V',q',hq',he',hs',X',j',hj',hr',t,ht,st⟩ :=
    base_change_tower f p c O hd q j hr
  have sl := st.paste_vert sq
  obtain ⟨u,hu,hb,hg'⟩ := transport_open_arrows D.t D.s sl a g ρ hbase h hs hg
  have : IsDominant t := ⟨t.surjective.denseRange⟩
  refine ⟨N',p',m,hm,c',hc',O',hd',hi',V',q',hq',he',hs',X',j',hj',hr',F,hF,hKF,
    Y,ρ,hsm,hY,hgi,e,t ≫ g,by infer_instance,t ≫ a,u,hdim,hsec,?_,?_,hu,?_,hg'⟩
  · rw [Category.assoc,hbase,sl.w]; simp only [Category.assoc]
  · rw [ha,← Category.assoc,st.w,Category.assoc,hα]; simp only [Category.assoc]
  · simpa only [Category.assoc] using hb

#print axioms certificate_of_field
end
end Positive.Whole
