import PositiveTargetOutside
import PositiveConnectedComplete
open scoped TensorProduct
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

variable {n m l r : ℕ}
open OAI.NumberTheory.Transcendence.Arith.Local
def DominatesOffClosed (u : Eqns k) (P : Projected qbar (Fin k ⊕ Fin r))
    {M : IntermediateField ℚ ℂ} [NumberField M] {X : Scheme.{0}} {π : X ⟶ Sp M}
    (e : ProjectiveEmbedding π) (he : e.n = r) : Prop :=
  ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
    ∃ O : Set (Spec (CommRingCat.of (qbar ⊗[ℤ] U))), IsOpen O ∧
      (∃ y, coordinates T y ∈ points u ∧ chartPoint T y default ∈ O) ∧
      ∀ y, coordinates T y ∈ points u → chartPoint T y default ∈ O →
        ∃ (x : X.pt qbar) (i : Fin e.n),
          π.pt x = Sp.pt (IntermediateField.inclusion (nf_le_qbar M)).toRingHom ∧
          x.support ∈ (e.patch i).U ∧ x.support ∉ Z ∧
          ∀ a, OrbitChart.Rel (D := D) a y →
            (fun j => (e.patch i).ev x (Fin.cast he.symm j)) ∈ atlasValues T P (RingHom.id qbar) a

def GeometricTargets (R : TargetRule) (F : IntermediateField ℚ ℂ) (u : Eqns k)
    (P : Projected qbar (Fin k ⊕ Fin r)) : Prop :=
  ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
    ∃ (X : Scheme.{0}) (π : X ⟶ Sp M) (_ : IsProper π) (_ : Smooth π) (_ : IsIntegral X)
      (_ : GeometricallyIrreducible π) (e : ProjectiveEmbedding π) (he : e.n = r),
      0 < topologicalKrullDim X ∧ HasSection π ∧ DominatesOffClosed T u P e he ∧
        ∀ (α : M) (c : Coeff) (q : EqProjective), c.Represents α → q.Encodes α e → R M α c e.n q

theorem open_of_geometric {g : Coeff × EqProjective →. Poly} (hg : CutsTarget g)
    {R : TargetRule} {F : IntermediateField ℚ ℂ} {u : Eqns k}
    {P : Projected qbar (Fin k ⊕ Fin r)} (h : GeometricTargets T R F u P) :
    OpenTargets T g (RealizedRule (ConnectedTest R)) F u P := by
  intro M hM hFM
  obtain ⟨X,π,hp,hs,hi,hgeom,e,he,hd,⟨H,ha,m,hm,s',hn⟩,ho,hr⟩ := h M hFM
  subst r
  obtain ⟨α,c,_,hc,_⟩ := joint_code M (fun _ : Unit => (0 : M))
  obtain ⟨q,hq⟩ := EqProjective.exists_encodes e hc
  obtain ⟨p,hp',_,Z,hZ,hne,_,hcut,_⟩ := hg M X π H ha m hm s' hn e α c q hc hq hd
  obtain ⟨O,hO,hw,hy⟩ := ho Z hZ hne
  refine ⟨α,c,q,hc,connected_test_complete hc hq hd (hr α c q hc hq),p,hp',O,hO,hw,?_⟩
  intro y hu hyO
  obtain ⟨x,i,hx,hU,hz,hv⟩ := hy y hu hyO
  exact ⟨_,target_outside hq hcut x hx i hU hz,hv⟩

#print axioms open_of_geometric
end
end Positive
