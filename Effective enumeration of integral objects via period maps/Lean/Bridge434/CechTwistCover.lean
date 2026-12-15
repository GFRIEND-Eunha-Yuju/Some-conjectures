import CechTwistField
import CechCoordinates

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open OAI.NumberTheory.Transcendence.Arith Bridge434.Inertia Q478.Forms IntermediateField
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2300
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {K M : IntermediateField ℚ ℂ} [NumberField K] [NumberField M]
  [Algebra K M] [IsGalois K M] (s : List (𝓞 K))
  {D : Atlas (placeOpen K s).toScheme}
  {x : Spec (CommRingCat.of M) ⟶ D.U} (c : Twist K D x)
  {B : Type} [MulAction (M ≃ₐ[K] M) B]
  (r : B → {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  (hr : ∀ σ b, r (σ • b) = c.move σ (r b))
  {A : Type} [CommRing A] [Algebra (𝓞 K) A]
  (i : D.U ≅ Spec (CommRingCat.of A))
  (hi : i.hom ≫ affineMap (𝓞 K) A = D.p ≫ (placeOpen K s).ι)
  (hx : x ≫ D.p ≫ (placeOpen K s).ι = affineMap (𝓞 K) M)

include hi hx in
theorem cover_of_sheets (hs : ∃ a ∈ s, a ≠ 0)
    (l : List A) (hl : Algebra.adjoin (𝓞 K) {a | a ∈ l} = ⊤)
    (h : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
      ∃ b : B, ∃ (p : Ideal (𝓞 (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b))))
        (_ : p.IsPrime), p.LiesOver v.asIdeal ∧ p.ramificationIdx (𝓞 K) = 1 ∧
        ∀ z ∈ (l.map (c.sourceSheets r hr i.hom)).map (sheetEvaluation K M b), integralAt p z) :
    ∃ (I : Finset (Place (placeOpen K s).ι)) (f : Place (placeOpen K s).ι → B)
      (Y : I → Scheme.{0}) (a : (∐ Y) ⟶ (placeOpen K s).toScheme) (z : (∐ Y) ⟶ D.U),
      Etale a ∧ Surjective a ∧ z ≫ D.p = a ∧
      ∀ t : I, ∃ g : Spec (CommRingCat.of
          (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (f t.val)))) ⟶ Y t,
        affineMap (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (f t.val))) M ≫
          g ≫ Sigma.ι Y t ≫ z = (r (f t.val)).val ≫ D.s ∧
        IsPullback g (affineMap K (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) (f t.val))))
          (Sigma.ι Y t ≫ a ≫ (placeOpen K s).ι) (affineMap (𝓞 K) K) := by
  let L := fun b : B => fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b)
  let φ := c.sourcePoint r hr i.hom (placeOpen K s).ι hi hx
  have hc : (i.inv ≫ D.p) ≫ (placeOpen K s).ι = affineMap (𝓞 K) A := by
    rw [Category.assoc, ← hi, Iso.inv_hom_id_assoc]
  have hv : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
      ∃ b : B, ∃ (p : Ideal (𝓞 (L b))) (_ : p.IsPrime), p.LiesOver v.asIdeal ∧
        p.ramificationIdx (𝓞 K) = 1 ∧ ∀ z ∈ l.map (φ b), integralAt p z := by
    intro v hv
    obtain ⟨b, p, hp, ho, he, hz⟩ := h v hv
    rw [List.map_map] at hz
    exact ⟨b, p, hp, ho, he, hz⟩
  obtain ⟨I, f, Y, a, z, he, hs', hz, ht⟩ :=
    coordinates_everywhere (fun _ : B => A) s D.p (fun _ => i.inv)
      L φ hs (fun _ => hc) (fun _ => l) (fun _ => hl) hv
  refine ⟨I, f, Y, a, z, he, hs', hz, ?_⟩
  intro t
  obtain ⟨g, hg, hpb⟩ := ht t
  refine ⟨g, ?_, hpb⟩
  rw [hg, ← Category.assoc]
  have eq := c.sourcePoint_spec r hr i.hom (placeOpen K s).ι hi hx (f t.val)
  exact (congrArg (fun k => k ≫ i.inv) eq).trans (by simp)

#print axioms cover_of_sheets
end
end Bridge434.Cech.Twist
