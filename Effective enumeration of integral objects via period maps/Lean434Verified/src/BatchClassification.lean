import PositiveNode
import EtaleAtlas
import CechGaugeRelation
import GaloisPairOpen

/-!
# Global completeness and separation of the output rows

An integral presentation of a descent object includes its surjective étale cover.
Two presentations can have different domains. We keep the actual common-refinement
isomorphism relation, and use a dependent pair for a row in a batch of variable size.
No choice of a geometric frame, common field, or cohomology representative is required
as an input to the classification.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

structure Descent {S : Scheme.{0}} (D : Atlas S) where
  V : Scheme.{0}
  p : V ⟶ S
  [et : Etale p]
  [surj : Surjective p]
  datum : Datum D p

attribute [instance] Descent.et Descent.surj

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {a m : ℕ} {z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U)}
  (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D)

abbrev Row := Σ i : Fin m, Fin (L i).t

/-- A row is represented by a frame of the specified integral datum over the *output*
field. The twist attached to the frame may differ from the printed one by gauge. -/
def InBatch (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (B : Batch D) (X : Descent D) (j : Fin B.t) : Prop :=
  letI := B.nf
  letI : Algebra K B.M := (IntermediateField.inclusion B.h).toRingHom.toAlgebra
  ∃ F : X.datum.Frame (affineMap K B.M ≫ b), F.anchor = B.x ∧
    ∃ c : Twist K D B.x, (∀ σ, F.galoisArrow σ = c.arrow σ) ∧ c.Gauge (B.f j)

def Represents (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (X : Descent D) (r : Row L) : Prop := InBatch b (L r.1) X r.2

variable {L} {B : Batch D} {w : Spec (CommRingCat.of qbar) ⟶ D.U}
  {X Y : Descent D} {i j : Fin B.t}

theorem geometric_anchor (hB : Batch.Correct b w B) (hi : InBatch b B X i) :
    ∃ F : X.datum.Frame (jointBase K ≫ b), F.anchor = w := by
  let _ := B.nf
  let _ : Algebra K B.M := (IntermediateField.inclusion B.h).toRingHom.toAlgebra
  obtain ⟨F,hF,_⟩ := hi
  have e : jointBase B.M ≫ affineMap K B.M ≫ b = jointBase K ≫ b := by
    rw [← Category.assoc]
    exact congrArg (fun k => k ≫ b) (joint_comp B.h)
  exact ⟨F.restrict (jointBase B.M) e, (F.anchor_pull _ e).trans (by rw [hF]; exact hB.1)⟩

theorem within_batch (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
    (hB : Batch.Correct b w B) (hi : InBatch b B X i) (hj : InBatch b B Y j) :
    Nonempty (CrossIso X.datum Y.datum) ↔ i = j := by
  let _ := B.nf
  let _ := B.gal
  let _ : Algebra K B.M := (IntermediateField.inclusion B.h).toRingHom.toAlgebra
  let _ : IsGalois K B.M := IsGalois.tower_top_of_isGalois ℚ K B.M
  obtain ⟨hllp,hqc,hqs⟩ := generic_open_properties (placeOpen K s) b hb
  obtain ⟨F,hF,c,hc,ci⟩ := hi
  obtain ⟨G,hG,d,hd,dj⟩ := hj
  rw [crossIso_iff_twistGauge (K := K) (M := B.M) (f := b) F G hllp c d hF hG hc hd]
  constructor
  · intro h
    exact (hB.2.2 c).2 i j ci (h.trans dj)
  · rintro rfl
    exact ci.trans dj.symm

variable (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
  (hz : Complete (D := D) b z) (hL : ∀ i, Batch.Correct b (z (g i).val) (L i))

include hz hL in
theorem total (X : Descent D) : ∃ r : Row L, Represents L b X r := by
  obtain ⟨u,hu⟩ := etale_surjective_lift (K := qbar) X.p (jointBase K ≫ b)
  let F : X.datum.Frame (jointBase K ≫ b) := X.datum.canonicalFrame.restrict u hu
  obtain ⟨i,⟨G,hG⟩,_⟩ := OrbitChart.unique_anchor z g F (hz.2 X.datum F)
  obtain ⟨H,hH,c,hc,j,hj,_⟩ := (hL i).unique_row G hG
  exact ⟨⟨i,j⟩,H,hH,c,hc,hj⟩

include hL in
theorem realized (r : Row L) : ∃ X : Descent D, Represents L b X r := by
  rcases r with ⟨i,j⟩
  let _ := (L i).nf
  let _ : Algebra K (L i).M := (IntermediateField.inclusion (L i).h).toRingHom.toAlgebra
  obtain ⟨V,p,he,hs,d,F,hF,hc⟩ := (hL i).exists_frame j
  refine ⟨⟨V,p,d⟩, ?_⟩
  change InBatch b (L i) ⟨V,p,d⟩ j
  exact ⟨F,hF,(L i).f j,hc,Twist.gauge_refl _⟩

include hb hL in
theorem cross_iff {r t : Row L} (hr : Represents L b X r) (ht : Represents L b Y t) :
    Nonempty (CrossIso X.datum Y.datum) ↔ r = t := by
  rcases r with ⟨i,j⟩
  rcases t with ⟨k,l⟩
  change InBatch b (L i) X j at hr
  change InBatch b (L k) Y l at ht
  constructor
  · rintro ⟨e⟩
    obtain ⟨F,hF⟩ := geometric_anchor (hL i) hr
    obtain ⟨G,hG⟩ := geometric_anchor (hL k) ht
    have hik : i = k := OrbitChart.same_index z g F G hF hG e
    subst k
    have hjl := (within_batch hb (hL i) hr ht).mp ⟨e⟩
    exact congrArg (Sigma.mk i) hjl
  · intro eq
    cases eq
    exact (within_batch hb (hL i) hr ht).mpr rfl

include hb hz hL in
theorem exactly_once (X : Descent D) : ∃! r : Row L, Represents L b X r := by
  obtain ⟨r,hr⟩ := total g hz hL X
  exact ⟨r,hr,fun t ht => (cross_iff g hb hL ht hr).mp ((cross_iff g hb hL hr hr).mpr rfl)⟩

/-- A specification solely about the presentation and the finite output. -/
def Exact (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (L : Fin m → Batch D) : Prop :=
  (∀ X : Descent D, ∃! r : Row L, Represents L b X r) ∧
  (∀ r : Row L, ∃ X : Descent D, Represents L b X r) ∧
  ∀ X Y : Descent D, ∀ r t : Row L, Represents L b X r → Represents L b Y t →
    (Nonempty (CrossIso X.datum Y.datum) ↔ r = t)

include hb hz hL in
theorem exact_of_complete : Exact b L :=
  ⟨exactly_once g hb hz hL, realized g hL, fun _ _ _ _ => cross_iff g hb hL⟩

#print axioms exact_of_complete
end
end Positive.Output
