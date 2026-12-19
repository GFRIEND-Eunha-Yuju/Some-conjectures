import TestProjective48Stages

/-! # Equivariant projective modifications over the field of definition

At every step the original smooth open remains dense *upstairs*.  The proof
uses the Cartier exceptional ideal, not an inference from surjectivity.
The transition is taken over the number field before choosing a complex place.
-/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech Set
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
namespace Positive.Whole.AtlasAction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S Z N Y : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ}
  {α : Z ⟶ D.U} {z : Z ⟶ Sp K} (A : AtlasAction D α z)

/-- A possibly singular modification of an affine node, with a strict action. -/
structure ArithmeticStage [LocallyOfFiniteType z] where
  X : Scheme.{0}
  p : X ⟶ Z
  [proj : IsProjective p]
  [iso : IsIso (p ∣_ z.smoothLocus)]
  B : AtlasAction D (p ≫ α) (p ≫ z)
  eqv : B.Equivariant A p
  dense : Dense ((p ⁻¹ᵁ z.smoothLocus : X.Opens) : Set X)

namespace ArithmeticStage
attribute [instance] proj iso
variable [LocallyOfFiniteType z]

/-- Density survives arbitrary blowup, even without a regular centre. -/
theorem lift_dense {I : N.IdealSheafData} {q : Y ⟶ N} (b : I.IsBlowup q)
    {V : Set N} (d : Dense V) : Dense (q ⁻¹' V) := by
  let U := I.support.compl
  have := b.isIso_restrict U (fun _ hx ↦ hx)
  let W := q ⁻¹ᵁ U
  have dw : DenseRange W.ι := by
    rw [DenseRange,W.range_ι]
    have h := b.isCartier.dense_compl
    rw [support_comap] at h
    exact h
  have : IsOpenImmersion (W.ι ≫ q) := by rw [← morphismRestrict_ι]; infer_instance
  have hd : Dense ((W.ι ≫ q) ⁻¹' V) := d.preimage (W.ι ≫ q).isOpenMap
  apply (dw.comp (f := (Subtype.val : ↥((W.ι ≫ q) ⁻¹' V) → _))
    hd.denseRange_val W.ι.continuous).mono
  rintro _ ⟨y,rfl⟩
  exact y.property

def start [AlgebraicGeometry.IsReduced Z] : ArithmeticStage A := by
  have m := A.initial z.smoothLocus
  exact { X := Z, p := 𝟙 Z, proj := m.1, B := m.2.2.choose,
          eqv := m.2.2.choose_spec, dense := z.dense_smoothLocus_of_perfectField }

variable {A} (M : ArithmeticStage A)

theorem modified : A.Modified z.smoothLocus M.p :=
  ⟨M.proj,M.iso,M.B,M.eqv⟩

theorem surj [AlgebraicGeometry.IsReduced Z] : Surjective M.p := by
  have := IsProjective.isProper M.p
  have e : (z.smoothLocus : Set Z) ⊆ range M.p := by
    intro x hx
    obtain ⟨y,hy⟩ := (M.p ∣_ z.smoothLocus).surjective ⟨x,hx⟩
    refine ⟨(M.p ⁻¹ᵁ z.smoothLocus).ι y,?_⟩
    change ((M.p ⁻¹ᵁ z.smoothLocus).ι ≫ M.p) y = x
    rw [← morphismRestrict_ι]
    exact congrArg z.smoothLocus.ι hy
  constructor
  intro x
  exact (closure_minimal e M.p.isClosedMap.isClosed_range)
    (z.dense_smoothLocus_of_perfectField x)

variable [GroupoidLaws D] [IsAffine Z]

def centre : M.X.IdealSheafData := by
  have := IsProjective.isProper M.p
  exact vanishingIdeal (M.p ≫ z).smoothLocus.compl

theorem stepped : A.Modified z.smoothLocus (M.centre.π ≫ M.p) := by
  have := IsProjective.isProper M.p
  exact M.modified.blow_singular le_rfl M.centre.isBlowup_π

def step : ArithmeticStage A where
  X := M.centre.blowup
  p := M.centre.π ≫ M.p
  proj := M.stepped.1
  iso := M.stepped.2.1
  B := M.stepped.2.2.choose
  eqv := M.stepped.2.2.choose_spec
  dense := lift_dense M.centre.isBlowup_π M.dense

variable (A) [AlgebraicGeometry.IsReduced Z]

def tower : ℕ → ArithmeticStage A
  | 0 => start A
  | n+1 => (tower n).step

theorem transition (n : ℕ) :
    ∃ q : (tower A (n+1)).X ⟶ (tower A n).X, (tower A n).centre.IsBlowup q ∧
      q ≫ (tower A n).p = (tower A (n+1)).p :=
  ⟨_, (tower A n).centre.isBlowup_π, rfl⟩

variable {A} [NumberField K] [QuasiCompact D.t] [QuasiSeparated D.t]
    [LocallyOfFiniteType D.p] [IsAffineHom z] {b : Sp K ⟶ S}

omit [IsAffine Z] in
/-- Only the complex cover and its general-type window are input; none of
    the modification, arithmetic action or projective coordinates are. -/
theorem certificate (e : z ≫ b = α ≫ D.p) (σ : K →+* ℂ)
    (w : ComplexWindow (M.B.baseChange (IsPullback.of_hasPullback (M.p ≫ z) (Sp.map σ)))
      (pullback.fst (M.p ≫ z) (Sp.map σ) ⁻¹ᵁ (M.p ⁻¹ᵁ z.smoothLocus))) :
    HasAtlasCertificate D α z :=
  ProjectiveModel.certificate e M.p M.B M.eqv z.smoothLocus A.smooth_saturated
    z.dense_smoothLocus_of_perfectField M.iso (IsPullback.of_hasPullback _ _)
      (M.B.baseChange_equivariant (IsPullback.of_hasPullback _ _)) w

#print axioms lift_dense
#print axioms surj
#print axioms transition
#print axioms certificate
end ArithmeticStage
end
end Positive.Whole.AtlasAction
