import PositiveSignBlow
import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

variable {U X Y Z : Scheme.{0}} {κ : Type}

def SignComparable (I J : X.IdealSheafData) (p : Y ⟶ X) : Prop :=
  ∀ y : Y, (I.comap p).stalk y ≤ (J.comap p).stalk y ∨
    (J.comap p).stalk y ≤ (I.comap p).stalk y

theorem SignComparable.precomp {I J : X.IdealSheafData} {p : Y ⟶ X}
    (h : SignComparable I J p) (q : Z ⟶ Y) : SignComparable I J (q ≫ p) := by
  intro z
  rw [comap_comp,comap_comp,stalk_comap _ q,stalk_comap _ q]
  exact (h (q z)).imp (fun e => Ideal.map_mono e) (fun e => Ideal.map_mono e)

theorem sign_blow_family (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Sp ℂ)
    [IsProjective f] (I J : κ → X.IdealSheafData)
    (hi : ∀ k, (I k).comap j = ⊤) (hj : ∀ k, (J k).comap j = ⊤) (s : Finset κ) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X) (i : U ⟶ Y), IsOpenImmersion i ∧ i ≫ p = j ∧
      IsProjective (p ≫ f) ∧ ∀ k ∈ s, SignComparable (I k) (J k) p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X,𝟙 X,j,inferInstance,Category.comp_id _,by rw [Category.id_comp]; infer_instance,by simp⟩
  | @insert k s _ ih =>
    obtain ⟨Y,p,i,oi,ep,hp,hs⟩ := ih
    obtain ⟨Z,q,l,ol,eq,hq,hk⟩ := sign_blow i (p ≫ f) ((I k).comap p) ((J k).comap p)
      (by rw [← comap_comp,ep,hi]) (by rw [← comap_comp,ep,hj])
    refine ⟨Z,q ≫ p,l,ol,by rw [← Category.assoc,eq,ep],by rw [Category.assoc]; exact hq,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · intro z
      rw [comap_comp,comap_comp]
      exact hk z
    · exact (hs t ht).precomp q

theorem sign_resolve [Resolution] (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Sp ℂ)
    [IsProjective f] [Smooth (j ≫ f)] [Finite κ] (I J : κ → X.IdealSheafData)
    (hi : ∀ k, (I k).comap j = ⊤) (hj : ∀ k, (J k).comap j = ⊤) :
    ∃ (M : Resolution.Model (j ≫ f)) (p : M.Y ⟶ X), M.j ≫ p = j ∧
      p ≫ f = M.π ∧ IsProjective M.π ∧ ∀ k, SignComparable (I k) (J k) p := by
  letI := Fintype.ofFinite κ
  obtain ⟨Y,p,i,oi,ep,hp,hs⟩ := sign_blow_family j f I J hi hj Finset.univ
  have := IsProjective.isQuasiProjective (p ≫ f)
  have eu : i ≫ p ≫ f = j ≫ f := by rw [← Category.assoc,ep]
  obtain ⟨M,q,r⟩ := Resolution.resolve i (p ≫ f) (by rw [eu]; infer_instance)
  rw [← eu]
  refine ⟨M,q ≫ p,by rw [← Category.assoc,r.comm,ep],?_,r.projective_comp hp,?_⟩
  · rw [Category.assoc,r.over]
  · exact fun k => (hs k (Finset.mem_univ _)).precomp q

end Positive
