import Q474.Counter.CommonLift
import Q474.Counter.OutsideOpen
import Q474.Counter.DoubleContactTail

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
open scoped Classical NumberField
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 5000
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {n k : ℕ} {X U Y : SchFT K}

def OpenOrbit (r : (Bool × Option α) ≃ Fin k) (t : U ⟶ (orbitAP K r).obj)
    (j : U ⟶ Y) (W : Y.X.Opens) (Q : Patch Y.π) (a : K) (v : Poly × Poly × ℕ)
    (g : α → K) (hg : ∀ i, g i ≠ 0) (B : ℕ) : Prop :=
  ∀ m : ℕ, B < m → ∃ u : U.X.pt K,
    (t.hom ≫ (orbitIso K r).hom).pt u = torusOrbit g hg m ∧
    (j.hom.pt u).support ∈ W ∧
    (j.hom.pt u).support ∈ ((Q.outside a v.1 : Set Y.X) ∩ (Q.outside a v.2.1 : Set Y.X))

set_option maxHeartbeats 4000000 in
theorem effective_open_orbit (hnz : EffectiveTorusNonzero) :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ ESCH K U Y,
      INPUT (k : ℕ), ALL (r : (Bool × Option α) ≃ Fin k),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ
      INPUT (t : U ⟶ (orbitAP K r).obj) (j : U ⟶ Y) (W : Y.X.Opens)
        (s : Shape) (f : Y ⟶ target s (base (Sp K))) (i : Fin s.n)
        (a : K) (rel : List Rational.Code) (v : Poly × Poly × ℕ) (g : α → K),
      ALL [IsIntegral Y.X] (_ : IsOpenImmersion t.hom) (_ : IsOpenImmersion j.hom)
        (_ : Nonempty U.X) (_ : (W : Set Y.X).Nonempty) (hf : IsClosedImmersion f.hom)
        (_ : ((((shapeEmbedding f hf).patch i).outside a v.1 : Set Y.X) ∩
          (((shapeEmbedding f hf).patch i).outside a v.2.1 : Set Y.X)).Nonempty)
        (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (hg : ∀ i, g i ≠ 0)
        (_ : ∀ b : α → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m)),
      FIND B : ℕ, OpenOrbit r t j W ((shapeEmbedding f hf).patch i) a v g hg B) := by
  unfold EffectiveTorusNonzero at hnz
  eff_intro' α K U Y k r t j W s f i a rel v g ht hj hu hw hf hv hgen ha hr hg hind
  let Q := (shapeEmbedding f hf).patch i
  let V := W ⊓ (Q.outside a v.1 ⊓ Q.outside a v.2.1)
  have hV : (V : Set Y.X).Nonempty := nonempty_preirreducible_inter W.isOpen
    ((Q.outside a v.1).isOpen.inter (Q.outside a v.2.1).isOpen) hw hv
  eff_have : getE (orbitAP K r)
  · eff_apply orbitAP_data K α k r <;> eff
  eff_have : getE V
  · eff_apply effective_double_outside K Y s f i a v.1 v.2.1 W hf <;> eff
  eff_obtain d hd := effective_common_lift α K U Y k r t j V ht hj hu hV
  all_goals try eff
  eff_obtain B hB := hnz α K a rel g d hgen ha hr hg hind hd.1
  all_goals try eff
  eff_use B
  · eff
  intro m hm
  exact hd.2 K (torusOrbit g hg m) (by rw [torusOrbit,Sp.toRingHom_pt]; exact hB m hm)

set_option maxHeartbeats 3000000 in
theorem OpenOrbit.to_lifted (r : (Bool × Option α) ≃ Fin k) (t : U ⟶ (orbitAP K r).obj)
    (j : U ⟶ Y) (W : Y.X.Opens) (Q : Patch Y.π) (a : K) (v : Poly × Poly × ℕ)
    (g : α → K) (hg : ∀ i, g i ≠ 0) (B B' : ℕ)
    (h : OpenOrbit r t j W Q a v g hg B) (hle : B ≤ B')
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ))
    (e : Sp (AddMonoidAlgebra K (Option α → ℤ)) ⟶ X.X) (q : Y ⟶ X)
    (hc : j.hom ≫ q.hom = (t.hom ≫ (orbitIso K r).hom) ≫ e)
    (I J : Y.X.IdealSheafData) {A : Y.X.Modules}
    (H₁ : Presentation (FixedRank.logCanonicalBundle Y.π I))
    (H₂ : Presentation (FixedRank.logCanonicalBundle Y.π J)) (G : Presentation A)
    (l : ℕ)
    (hh : ∀ (m : ℕ), 0 < m → ∀ u : U.X.pt K,
      (t.hom ≫ (orbitIso K r).hom).pt u = torusOrbit g hg m →
      (j.hom.pt u).support ∈ W →
      (j.hom.pt u).support ∈ ((Q.outside a v.1 : Set Y.X) ∩ (Q.outside a v.2.1 : Set Y.X)) →
      (j.hom.pt u).support ∉ I.support → (j.hom.pt u).support ∉ J.support →
      (∑ i, projectiveHeight (fun z : ↥(p i).coeff.support =>
        (torusOrbit g hg m).toRingHom (single z.val 1))) ≤
        (l : ℝ) * H₁.height (j.hom.pt u) + H₂.height (j.hom.pt u) ∧
      G.height (j.hom.pt u) = projectiveHeight (fun i : Option (Option α) =>
        i.elim 1 (fun z => (torusOrbit g hg m).toRingHom
          (single (Pi.basisFun ℤ (Option α) z) 1)))) :
    liftedContactTail g hg p e q I J H₁ H₂ G Q a l B' v := by
  intro m hm
  obtain ⟨u,hu,hw,ho⟩ := h m (lt_of_le_of_lt hle hm)
  have hm' : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm
  refine ⟨j.hom.pt u,?_,?_,ho,hh m hm' u hu hw ho⟩
  · have hz := (stratum_orbit_values (t.hom ≫ (orbitIso K r).hom) g hg m hm' u hu).1
    rw [Category.assoc,orbitIso_over,Scheme.pt.pt_comp,t.pt_over] at hz
    rw [j.pt_over,hz]
  · rw [← Scheme.pt.pt_comp,hc,Scheme.pt.pt_comp,hu]

end
end Q474.Counter
