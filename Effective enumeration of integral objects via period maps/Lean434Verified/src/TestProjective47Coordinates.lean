import TestProjective47

/-! # Recovering the search's positive coordinate count from projectivity

Construct the change of projective coordinates as a scheme isomorphism.
No hypothesis on the number of generators or the field of definition is needed. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Whole.ProjectiveModel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section Coordinates
variable {ι κ : Type}

private theorem permute (e : ι ≃ κ) :
    ∃ f : PSpace ι ⟶ PSpace κ, PSpace.HasCoords f (fun j ↦ PSpace.X (e.symm j)) := by
  apply PSpace.exists_hom (L := PSpace.O1 ι)
  refine ⟨fun j ↦ PSpace.reg_X _,fun x ↦ ?_⟩
  obtain ⟨i,h⟩ := PSpace.hasCoords_X.exists_isUnit x
  exact ⟨e i,by simpa using h⟩

private theorem cancel_permute {e : ι ≃ κ} {f : PSpace ι ⟶ PSpace κ} {g : PSpace κ ⟶ PSpace ι}
    (hf : PSpace.HasCoords f (fun j ↦ PSpace.X (e.symm j)))
    (hg : PSpace.HasCoords g (fun i ↦ PSpace.X (e i))) : f ≫ g = 𝟙 _ := by
  obtain ⟨u,hu⟩ := hf.exists_scale (PSpace.hasCoords_pull_X f)
  apply (hg.comp f).unique
  exact PSpace.hasCoords_X.scale_of u (fun i ↦ by simpa using hu (e i))

/-- Relabelling coordinates commutes with the projection, at the level of schemes. -/
theorem relabel (e : ι ≃ κ) : Nonempty (PSpace ι ≅ PSpace κ) := by
  obtain ⟨f,hf⟩ := permute e
  obtain ⟨g,hg⟩ := permute e.symm
  exact ⟨⟨f,g,cancel_permute (e := e) hf hg,cancel_permute (e := e.symm) hg hf⟩⟩

variable {N Z : Scheme.{0}}

theorem coordinates (p : N ⟶ Z) [IsProjective p] [Nonempty N] :
    ∃ (m : ℕ) (_ : 0 < m) (c : N ⟶ PSpace (Fin m)), IsClosedImmersion (prod.lift p c) := by
  obtain ⟨ι,hι,g,hg⟩ := IsProjective.embedding (f := p)
  let := Fintype.ofFinite ι
  obtain ⟨x⟩ := ‹Nonempty N›
  obtain ⟨i,_⟩ := PSpace.exists_mem_chart (g x)
  obtain ⟨e⟩ := relabel (Fintype.equivFin ι)
  refine ⟨Fintype.card ι, Fintype.card_pos_iff.mpr ⟨i⟩,g ≫ e.hom,?_⟩
  have he : prod.lift p (g ≫ e.hom) = prod.lift p g ≫ prod.map (𝟙 Z) e.hom := by
    apply prod.hom_ext <;> simp
  rw [he]
  infer_instance
end Coordinates

variable {S Z N : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {A : AtlasAction D α z}
  [NumberField K] [GroupoidLaws D] [QuasiCompact D.t] [QuasiSeparated D.t]
  [LocallyOfFiniteType D.p] [IsAffineHom z] [LocallyOfFiniteType z]

/-- A complex window on a projective modification suffices. There is no
assumption of finiteness, chosen coordinates, or a priori algebraic model
of the cover. The source is nonempty because the window is nonempty. -/
theorem certificate (e : z ≫ b = α ≫ D.p) (p : N ⟶ Z) [IsProjective p]
    (B : AtlasAction D (p ≫ α) (p ≫ z)) (eq : B.Equivariant A p)
    (O : Z.Opens) (hs : A.Saturated O) (hd : Dense (O : Set Z)) (hi : IsIso (p ∣_ O))
    {ρ : K →+* ℂ} {Y : Scheme.{0}} {v : Y ⟶ N} {π : Y ⟶ Sp ℂ} {a : Y ⟶ D.U}
    {C : AtlasAction D a π} (s : IsPullback v π (p ≫ z) (Sp.map ρ))
    (hv : (C.compBase (Sp.map ρ)).Equivariant B v)
    (h : ComplexWindow C (v ⁻¹ᵁ (p ⁻¹ᵁ O))) : HasAtlasCertificate D α z := by
  have : Nonempty N := by
    obtain ⟨V,q,_,_,_,_,_,_,⟨x,_⟩,_⟩ := h
    exact ⟨v (q x)⟩
  obtain ⟨m,hm,c,hc⟩ := coordinates p
  let M : ProjectiveModel A := ⟨N,p,m,hm,c,hc,B,eq,O,hs,hd,hi⟩
  exact M.certificate_of_complex e (M.complex_of_place s hv h)

#print axioms relabel
#print axioms coordinates
#print axioms certificate
end
end Positive.Whole.ProjectiveModel
