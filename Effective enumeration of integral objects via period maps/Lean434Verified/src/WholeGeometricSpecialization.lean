import WholeSpecializePatch
import WholeSpreadTarget
import WholeJointDescent
import PositiveModelRange

/-! # Proposition 4.2: specialization with the prescribed action on the node

Choose the algebraic point using a nonempty open in the image of the map,
not a separately chosen model point on the source. Recover the original node
and its action at this point. The nonempty domain, dominance, and big
canonical bundle are conclusions, not assumptions about the chosen fibre. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spread
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 5600
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}

section Split
variable {N Z B B₀ : Scheme.{0}} {a : Z ⟶ D.U} {π : Z ⟶ B₀}
  {v : N ⟶ Z} {ρ : N ⟶ B} {d : B ⟶ B₀} {z : B₀ ⟶ B} {u : Z ⟶ N}

theorem AtlasAction.recover_equivariant (C : AtlasAction D a π)
    (sv : IsPullback v ρ π d) (su : IsPullback u π ρ z) (hu : u ≫ v = 𝟙 _) :
    (C.compBase z).Equivariant (C.baseChange sv) u := by
  intro P r x y h
  change Carries C.act r x y at h
  apply (C.carries_baseChange_iff sv).mpr
  refine ⟨by simpa only [Category.assoc,hu,Category.comp_id] using h,?_⟩
  rw [Category.assoc, Category.assoc, su.w, ← Category.assoc, (C.ends h).2.2, Category.assoc]
end Split

/-- Simultaneously recover the whole finite étale surjection and its action,
while retaining the target of general type and dominance on the special fibre. -/
theorem geometric_of_model {A : Subalgebra qbar ℂ} [Algebra.FiniteType qbar A]
    {Z : Scheme.{0}} {a : Z ⟶ D.U} {π : Z ⟶ Sp qbar} (C : AtlasAction D a π) (R : Z.Opens)
    {N V : Scheme.{0}} {v : N ⟶ Z} {ρ : N ⟶ Sp A}
    (sn : IsPullback v ρ π (Sp.map (algebraMap qbar A)))
    {q : V ⟶ N} [IsFinite q] [Etale q] [Surjective q]
    {E : AtlasAction D (q ≫ v ≫ a) (q ≫ ρ)} (he : E.Equivariant (C.baseChange sn) q)
    {L : V.Opens} (hL : E.Saturated L) (hle : L ≤ q ⁻¹ᵁ (v ⁻¹ᵁ R))
    {Y : SFT (Sp A)} [Smooth Y.π] [IsProjective Y.π]
    {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X]
    (y : SFT.Cart (Sp.map A.val.toRingHom) T Y)
    (hd : 0 < topologicalKrullDim T.X) (hb : Big (canonical T.π))
    {g : L.toScheme ⟶ Y.X} (hg : E.Invariant L g) (eg : g ≫ Y.π = L.ι ≫ q ≫ ρ)
    (U : Y.X.Opens) (hu : (U : Set Y.X).Nonempty) (hr : (U : Set Y.X) ⊆ Set.range g) :
    GeometricPatch C R := by
  obtain ⟨z,hz,_,good⟩ := specialize_target y.pb hd hb U hu ⊤ (by exact Set.univ_nonempty)
  obtain ⟨u,su,huv⟩ := recover_node sn hz
  let w := Y.cart z
  let W := Y.baseChange z
  have hW := good w.pb
  let b := pullback.fst q u
  let r := pullback.snd q u
  have sq := IsPullback.of_hasPullback q u
  have hv : (C.compBase z).Equivariant (C.baseChange sn) u := C.recover_equivariant sn su huv
  obtain ⟨hf,het,hs,F,⟨_,hF,hL',hg'⟩,_⟩ :=
    specialize_patch_of_equivariant su sq w.pb he hL hg eg hv
  let f := specializeOpenMap (sq.paste_vert su) w.pb g eg
  have hf' : IsDominant f := hW.dominant hr (isPullback_specializeOpenMap ..)
  have : IsIntegral W.X := hW.integral
  have : GeometricallyIntegral W.π := hW.geom
  have : Smooth W.π := hW.smooth
  have hne : (b ⁻¹ᵁ L : Set (pullback q u : Scheme.{0})).Nonempty := by
    obtain ⟨x,_⟩ := f.denseRange.exists_mem_open isOpen_univ Set.univ_nonempty
    exact ⟨x.val,x.property⟩
  refine ⟨_,r,hf,het,hs,F,hF,_,hne,hL',?_,W,hW.smooth,hW.projective,inferInstance,
    hW.integral,hW.pos,hW.big,f,hf',hg',specializeOpenMap_snd ..⟩
  have e := specialize_patch_le sq hle
  rwa [← Scheme.Hom.comp_preimage u v, huv, Scheme.Hom.id_preimage] at e

#print axioms AtlasAction.recover_equivariant
#print axioms geometric_of_model
end
end Positive.Whole
