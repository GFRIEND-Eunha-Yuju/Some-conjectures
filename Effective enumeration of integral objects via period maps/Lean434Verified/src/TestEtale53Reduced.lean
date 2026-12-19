import TestEtale53Normalization

/-! # The scheme-theoretic comparison is a surjective closed immersion

The map from the given finite étale cover to the *scheme* pullback is
formally unramified, so analytic injectivity kills its entire off-diagonal,
including infinitesimal ambiguity. Surjectivity leaves at most a nilpotent
thickening. In particular this square is cartesian on all reduced tests.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 450000
namespace Positive.TheoremSix.Etale53
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open private diagonal_pt from SixKltFibre

variable {X Y B A : Scheme.{0}}

private theorem closed_of_bijective (m : A ⟶ B) [IsFinite m] [FormallyUnramified m]
    (σ : B ⟶ Sp ℂ) [LocallyOfFiniteType σ] {ρ : A ⟶ Sp ℂ} (w : m ≫ σ = ρ)
    (bij : Function.Bijective (m.an (s := s₀) w)) : IsClosedImmersion m ∧ Surjective m := by
  have rng : range (σ.anSupport s₀) ⊆ range m := by
    rintro _ ⟨z,rfl⟩
    exact (m.mem_range_an w z).mp (bij.2 z)
  refine ⟨(IsClosedImmersion.iff_isFinite_and_mono m).mpr ⟨inferInstance,?_⟩,
    ⟨fun x ↦ closure_minimal rng m.isClosedMap.isClosed_range (σ.denseRange_anSupport s₀ x)⟩⟩
  let l := pullback.fst m m
  let r := pullback.snd m m
  let τ := l ≫ m ≫ σ
  let δ := pullback.diagonal m
  have wl : l ≫ ρ = τ := by rw [← w]
  have wr : r ≫ ρ = τ := by rw [← w]; unfold τ l r; rw [pullback.condition_assoc]
  have ran : range (τ.anSupport s₀) ⊆ range δ := by
    rintro _ ⟨z,rfl⟩
    apply (diagonal_pt m z.val).mpr
    have h : m.an w (l.an wl z) = m.an w (r.an wr z) := by
      apply Subtype.ext
      change m.pt (l.pt z.val) = m.pt (r.pt z.val)
      rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,show l ≫ m = r ≫ m from pullback.condition]
    exact congrArg Subtype.val (bij.1 h)
  have sur : Surjective δ :=
    ⟨fun x ↦ closure_minimal ran δ.isClosedMap.isClosed_range (τ.denseRange_anSupport s₀ x)⟩
  exact (pullback.isIso_diagonal_iff m).mp
    ((isIso_iff_isOpenImmersion_and_surjective δ).mpr ⟨inferInstance,sur⟩)

private theorem compare (p : Y ⟶ X) (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    [LocallyOfFiniteType p] {β : Y ⟶ Sp ℂ} (wp : p ≫ π = β)
    (e : A ⟶ Y) [IsFinite e] [Etale e] {ρ : A ⟶ Sp ℂ} (w : e ≫ β = ρ)
    (R : B ⟶ X) [IsFinite R] (U : A ⟶ B) (f : e ≫ p = U ≫ R)
    (wu : U ≫ R ≫ π = ρ)
    (h : ∀ z : ρ.An s₀, R.an (π' := π) rfl (U.an wu z) = p.an wp (e.an w z))
    (iso : IsHomeomorph (fun z ↦ (⟨(e.an w z,U.an wu z),h z⟩ :
      {v : β.An s₀ × (R ≫ π).An s₀ // R.an (π' := π) rfl v.2 = p.an wp v.1}))) :
    IsClosedImmersion (pullback.lift e U f) ∧ Surjective (pullback.lift e U f) := by
  let m := pullback.lift e U f
  let l := pullback.fst p R
  let r := pullback.snd p R
  have ml : m ≫ l = e := pullback.lift_fst ..
  have mr : m ≫ r = U := pullback.lift_snd ..
  have : IsFinite (m ≫ l) := ml.symm ▸ (inferInstance : IsFinite e)
  have : FormallyUnramified (m ≫ l) := ml.symm ▸ (inferInstance : FormallyUnramified e)
  have := IsFinite.of_comp m l
  have := FormallyUnramified.of_comp m l
  let σ := l ≫ β
  have : LocallyOfFiniteType β := by rw [← wp]; infer_instance
  have wm : m ≫ σ = ρ := by unfold σ; rw [← Category.assoc,ml,w]
  have wr : r ≫ R ≫ π = σ := by unfold σ l r; rw [← pullback.condition_assoc,wp]
  apply closed_of_bijective m σ wm
  constructor
  · intro a b ab
    have eq : m.pt a.val = m.pt b.val := congrArg Subtype.val ab
    apply iso.injective
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change e.pt a.val = e.pt b.val
      rw [← ml,Scheme.pt.pt_comp,Scheme.pt.pt_comp,eq]
    · change U.pt a.val = U.pt b.val
      rw [← mr,Scheme.pt.pt_comp,Scheme.pt.pt_comp,eq]
  · intro z
    have c : R.an (π' := π) rfl (r.an wr z) = p.an wp (l.an (π' := β) rfl z) := by
      apply Subtype.ext
      change R.pt (r.pt z.val) = p.pt (l.pt z.val)
      rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,show l ≫ p = r ≫ R from pullback.condition]
    obtain ⟨a,ha⟩ := iso.surjective ⟨(_, _),c⟩
    have e1 : e.pt a.val = l.pt z.val := congrArg (fun t ↦ t.val.1.val) ha
    have e2 : U.pt a.val = r.pt z.val := congrArg (fun t ↦ t.val.2.val) ha
    refine ⟨a,Subtype.ext (Scheme.pt.ext ?_)⟩
    change a.val.hom ≫ m = z.val.hom
    apply pullback.hom_ext
    · rw [Category.assoc,ml]; exact congrArg Scheme.pt.hom e1
    · rw [Category.assoc,mr]; exact congrArg Scheme.pt.hom e2

variable {I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {v : I ⟶ Sp ℂ} {P : Resolution.Model v} {p : P.Y ⟶ X}

/-- The unmodified scheme pullback can differ from the original smooth
cover only by a thickening. No normality or separatedness of X is input. -/
theorem normalization_immersion (hp : P.Resolves i π p) (hd : DenseRange i)
    (cmp : ExceptionalComparison i hp.over s₀) (e : A ⟶ P.Y) [IsFinite e] [Etale e] :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    let m := pullback.lift e g.toNormalization g.toNormalization_fromNormalization.symm
    IsClosedImmersion m ∧ Surjective m := by
  have := hp.projective
  have := IsProjective.isProper p
  intro g
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite g.fromNormalization := Positive.Whole.nf_fromNormalization g π
  have wu : g.toNormalization ≫ g.fromNormalization ≫ π = e ≫ P.π := by
    rw [g.toNormalization_fromNormalization_assoc]; unfold g; rw [Category.assoc,hp.over]
  obtain ⟨_,h,iso⟩ := normalization_descent hp hd cmp e rfl
  exact compare p π hp.over e rfl g.fromNormalization g.toNormalization
    g.toNormalization_fromNormalization.symm wu h iso

/-- Even for a nonreduced test there is at most one lift. For a reduced
scheme there is always such a lift; the test need not be finite type. -/
theorem normalization_cartesian_reduced (hp : P.Resolves i π p) (hd : DenseRange i)
    (cmp : ExceptionalComparison i hp.over s₀) (e : A ⟶ P.Y) [IsFinite e] [Etale e] :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    ∀ {T : Scheme.{0}} [AlgebraicGeometry.IsReduced T] (a : T ⟶ P.Y)
      (b : T ⟶ g.normalization), a ≫ p = b ≫ g.fromNormalization →
        ∃! c : T ⟶ A, c ≫ e = a ∧ c ≫ g.toNormalization = b := by
  have := hp.projective
  have := IsProjective.isProper p
  intro g T red a b sq
  let m := pullback.lift e g.toNormalization g.toNormalization_fromNormalization.symm
  let t := pullback.lift a b sq
  obtain ⟨cl,sur⟩ := normalization_immersion hp hd cmp e
  have : IsIso (pullback.snd m t) := isIso_of_isClosedImmersion_of_surjective _
  let c := inv (pullback.snd m t) ≫ pullback.fst m t
  have cm : c ≫ m = t := by
    unfold c
    rw [Category.assoc,pullback.condition,IsIso.inv_hom_id_assoc]
  have ce : c ≫ e = a := by
    simpa only [m,t,Category.assoc,pullback.lift_fst] using
      congrArg (fun d ↦ d ≫ pullback.fst p g.fromNormalization) cm
  have cu : c ≫ g.toNormalization = b := by
    simpa only [m,t,Category.assoc,pullback.lift_snd] using
      congrArg (fun d ↦ d ≫ pullback.snd p g.fromNormalization) cm
  refine ⟨c,⟨ce,cu⟩,?_⟩
  rintro d ⟨de,du⟩
  apply (cancel_mono m).mp
  rw [cm]
  apply pullback.hom_ext <;> simp only [m,t,Category.assoc,pullback.lift_fst,pullback.lift_snd,de,du]

#print axioms normalization_immersion
#print axioms normalization_cartesian_reduced
end Positive.TheoremSix.Etale53
