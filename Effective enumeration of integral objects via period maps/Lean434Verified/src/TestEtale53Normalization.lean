import TestEtale53Branch

/-! # Effective analytic descent on the relative normalization

For an arbitrary finite étale map to the prescribed resolution, identify
its topological descent *on the nose* with the analytification of the
finite part of the Stein factorization. This does not use smoothness or
normality of the base, nor infer scheme-theoretic étaleness from topology.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
namespace Positive.TheoremSix.Etale53
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open private smooth_charts FibreStep.split_near from SixFibreStep

variable {X B I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {v : I ⟶ Sp ℂ} {P : Resolution.Model v} {p : P.Y ⟶ X}

omit [LocallyOfFiniteType π] in
/-- Use support inside a scheme fibre, not Hausdorffness of the total space. -/
private theorem discrete_an (r : B ⟶ X) [LocallyQuasiFinite r] (x : π.An s₀) :
    _root_.IsDiscrete (r.an (π' := π) rfl ⁻¹' {x}) := by
  have mem (b : (r ≫ π).An s₀) (e : r.an (π' := π) rfl b = x) :
      b.val.support ∈ r ⁻¹' {x.val.support} := by
    change r b.val.support = x.val.support
    rw [← Scheme.pt.support_pt, show r.pt b.val = x.val from congrArg Subtype.val e]
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro b hb
  obtain ⟨U,hU,eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (r.isDiscrete_preimage_singleton _) _ (mem b hb)
  refine ⟨(r ≫ π).anSupport s₀ ⁻¹' U,
    hU.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val),?_⟩
  ext a
  constructor
  · rintro ⟨ha,he⟩
    have e : a.val.support ∈ U ∩ r ⁻¹' {x.val.support} := ⟨ha,mem a he⟩
    rw [eq] at e
    exact Subtype.ext (Scheme.pt.rational_ext (r ≫ π) a.property b.property e)
  · intro he
    have e : b.val.support ∈ U ∩ r ⁻¹' {x.val.support} := by rw [eq]; exact rfl
    rw [show a = b from he]
    exact ⟨e.1,hb⟩

private theorem apply_factor (hp : P.Resolves i π p) (hd : DenseRange i)
    (cmp : ExceptionalComparison i hp.over s₀) {A : Scheme.{0}} (e : A ⟶ P.Y)
    [IsFinite e] [Etale e] {ρ : A ⟶ Sp ℂ} (w : e ≫ P.π = ρ)
    (R : B ⟶ X) [IsFinite R] (U : A ⟶ B) (f : U ≫ R = e ≫ p)
    (wu : U ≫ R ≫ π = ρ) (cu : ∀ b : (R ≫ π).An s₀, _root_.IsConnected (U.an wu ⁻¹' {b})) :
    let r := R.an (π' := π) (s := s₀) rfl
    let u := U.an (s := s₀) wu
    let q := e.an (s := s₀) w
    FinCovering r ∧ ∃ h : ∀ z, r (u z) = p.an hp.over (q z), IsHomeomorph (fun z ↦
      (⟨(q z,u z),h z⟩ : {v : P.π.An s₀ × (R ≫ π).An s₀ // r v.2 = p.an hp.over v.1})) := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  have : IsSFT ρ := by rw [← w]; exact ⟨⟩
  have := smooth_lpc P.π s₀
  intro r u q
  have h : ∀ z, r (u z) = p.an hp.over (q z) := by
    intro z; apply Subtype.ext
    change R.pt (U.pt z.val) = (e ≫ p).pt z.val
    rw [← Scheme.pt.pt_comp,f]
  have : IsProper (U ≫ R) := by rw [f]; infer_instance
  have := IsProper.of_comp U R
  have propu : IsProperMap u := U.isProperMap_an wu
  have suru : Function.Surjective u := fun b ↦ (cu b).nonempty
  let b : (⟨A,ρ⟩ : SchFT ℂ) ⟶ (⟨P.Y,P.π⟩ : SchFT ℂ) := ⟨e,w⟩
  obtain ⟨_,_,pr,sur,inj,_⟩ := analytic_resolution hp s₀ hd
  have allFibres (x : π.An s₀) : _root_.IsConnected (p.an hp.over ⁻¹' {x}) ∧
      VanishingLoops (p.an hp.over ⁻¹' {x}) := by
    by_cases hx : x ∈ locus i π s₀
    · have one : (p.an hp.over ⁻¹' {x}).Subsingleton := by
        have hi := inj.mono (preimage_mono (singleton_subset_iff.mpr hx))
        exact fun _ ha _ hb ↦ hi ha hb (subsingleton_singleton ha hb)
      exact ⟨⟨sur x,one.isPreconnected⟩,loops_on_open hp hd hx⟩
    exact (exceptionalComparison_iff_fibre_loops hp hd).mp cmp x hx
  suffices result : FinCovering r ∧ IsHomeomorph (fun z ↦
      (⟨(q z,u z),h z⟩ : {v : P.π.An s₀ × (R ≫ π).An s₀ //
        r v.2 = p.an hp.over v.1})) from ⟨result.1,h,result.2⟩
  refine descend_intermediate (p := p.an hp.over) (q := q) (u := u) (r := r)
    (pr.isClosedMap.isQuotientMap pr.continuous sur)
    (fun x ↦ (allFibres x).1) ?_ b.finCovering_pt
    (propu.isClosedMap.isQuotientMap propu.continuous suru)
    cu (discrete_an (π := π) R) h
  intro x
  have := resolution_fibre_lpc p hp.over x
  exact FibreStep.split_near smooth_charts pr x (allFibres x).1 (allFibres x).2

/-- The finite map here is the given composite's relative normalization;
the homeomorphism has the actual two structure maps as coordinates. -/
theorem normalization_descent (hp : P.Resolves i π p) (hd : DenseRange i)
    (cmp : ExceptionalComparison i hp.over s₀) {A : Scheme.{0}} (e : A ⟶ P.Y)
    [IsFinite e] [Etale e] {ρ : A ⟶ Sp ℂ} (w : e ≫ P.π = ρ) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    let wu : g.toNormalization ≫ g.fromNormalization ≫ π = ρ := by
      rw [g.toNormalization_fromNormalization_assoc]; unfold g; rw [Category.assoc,hp.over,w]
    let r := g.fromNormalization.an (π' := π) (s := s₀) rfl
    let u := g.toNormalization.an (s := s₀) wu
    let q := e.an (s := s₀) w
    FinCovering r ∧ ∃ h : ∀ z, r (u z) = p.an hp.over (q z), IsHomeomorph (fun z ↦
      (⟨(q z,u z),h z⟩ : {v : P.π.An s₀ × (g.fromNormalization ≫ π).An s₀ //
        r v.2 = p.an hp.over v.1})) := by
  have := hp.projective
  have := IsProjective.isProper p
  have ev : i ≫ π = v := by rw [← hp.comm,Category.assoc,hp.over,P.over]
  subst v
  intro g wu
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite g.fromNormalization := Positive.Whole.nf_fromNormalization g π
  exact apply_factor hp hd cmp e w g.fromNormalization g.toNormalization
    g.toNormalization_fromNormalization wu (KltFibre.normalization_connected hp hd e w)

#print axioms normalization_descent
end Positive.TheoremSix.Etale53
