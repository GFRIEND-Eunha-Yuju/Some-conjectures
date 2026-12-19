import TestModEnd42
import DengTensorMonodromy
import GenusIsolatedTransfer40

/-! A finite detector for an individual moving germ, for a countable real
isometry group. The stabilizer of a positive flag need not be finite. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm Q478.Cover Positive
open Positive.PathGeneration Positive.Active Positive.ResolutionAnalytic
open scoped Classical TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.TheoremSix.Isolated.Normal50
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading NodeCharts
open private through from TestModEnd42

section Linear
variable {E G P V : Type} [Group P] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : G → E → E) (L : G → V ≃ₗ[ℂ] V)

/-- Equivariant endomorphism-valued functions, not functions on a chosen list
of sheets. Evaluation at one sheet is injective even for an infinite fibre. -/
private def fields : Submodule ℂ (E → V →ₗ[ℂ] V) where
  carrier := {f | ∀ g d v, f (A g d) (L g v) = L g (f d v)}
  add_mem' := by
    intro f k hf hk g d v
    change f _ _ + k _ _ = L g (f d v + k d v)
    rw [map_add,hf g d v,hk g d v]
  zero_mem' := fun g _ _ ↦ (map_zero (L g)).symm
  smul_mem' := by
    intro c f hf g d v
    change c • f _ _ = L g (c • f d v)
    rw [map_smul,hf g d v]

private theorem fields_fd [FiniteDimensional ℂ V] (o : E) (ht : ∀ d, ∃ g, A g o = d) :
    FiniteDimensional ℂ (fields A L) := by
  let ev := (LinearMap.proj o : (E → V →ₗ[ℂ] V) →ₗ[ℂ] (V →ₗ[ℂ] V)).comp (fields A L).subtype
  apply FiniteDimensional.of_injective ev
  intro f k he
  change f.val o = k.val o at he
  apply Subtype.ext
  funext d
  obtain ⟨g,rfl⟩ := ht d
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (L g).surjective v
  rw [f.property,k.property,he]

variable (μ : P →* Equiv.Perm E) (hc : ∀ p g d, μ p (A g d) = A g (μ p d))

private def shift (hc : ∀ p g d, μ p (A g d) = A g (μ p d)) (p : P) (f : fields A L) :
    fields A L := ⟨fun d ↦ f.val (μ p d),by
  intro g d v
  change f.val (μ p (A g d)) (L g v) = L g (f.val (μ p d) v)
  rw [hc,f.property]⟩

private def linearize (hc : ∀ p g d, μ p (A g d) = A g (μ p d)) :
    P →* (fields A L ≃ₗ[ℂ] fields A L) where
  toFun p := {
    toFun := shift A L μ hc p⁻¹
    invFun := shift A L μ hc p
    left_inv := fun f ↦ Subtype.ext (funext fun d ↦ congrArg f.val
      (show μ p⁻¹ (μ p d) = d by simp))
    right_inv := fun f ↦ Subtype.ext (funext fun d ↦ congrArg f.val
      (show μ p (μ p⁻¹ d) = d by simp))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    apply LinearEquiv.ext
    intro f
    exact Subtype.ext (funext fun d ↦ congrArg f.val (show μ (1:P)⁻¹ d = d by simp))
  map_mul' p t := by
    apply LinearEquiv.ext
    intro f
    exact Subtype.ext (funext fun d ↦ congrArg f.val
      (show μ (p*t)⁻¹ d = μ t⁻¹ (μ p⁻¹ d) by simp))

include hc in
private theorem field_fixed {p : P} (h : linearize A L μ hc p = 1) (f : fields A L) (d : E) :
    f.val (μ p d) = f.val d := by
  have hi : linearize A L μ hc p⁻¹ = 1 := by rw [map_inv,h,inv_one]
  have e := congrArg (fun u : fields A L ≃ₗ[ℂ] fields A L ↦ (u f).val d) hi
  change f.val (μ p⁻¹⁻¹ d) = f.val d at e
  rwa [inv_inv] at e

variable [FiniteDimensional ℂ V] {M : Model V}

/-- A commuting permutation moving a flag is visible on the finite-dimensional
space: the Hermitian projections themselves are equivariant fields. -/
private theorem detects_flag (v : E → Flag M) (hinj : Function.Injective v)
    (iso : ∀ g w z, M.h (L g w) (L g z) = M.h w z)
    (fil : ∀ g d i w, L g w ∈ (v (A g d)).fil i ↔ w ∈ (v d).fil i)
    (hc : ∀ p g d, μ p (A g d) = A g (μ p d)) {p : P} {d : E} (hm : μ p d ≠ d) :
    linearize A L μ hc p ≠ 1 := by
  intro e
  apply hm
  apply hinj
  apply Flag.embedding_P.isEmbedding.injective
  funext i
  let f : fields A L := ⟨fun t ↦ ((v t).P i).toLinearMap,by
    intro g t z
    change (v (A g t)).P i (L g z) = L g ((v t).P i z)
    refine (v (A g t)).eq_of_h ((v (A g t)).P_mem _ _) ((fil g t i _).mpr ((v t).P_mem ..)) ?_
    intro w hw
    rw [(v (A g t)).h_P _ hw]
    obtain ⟨u,rfl⟩ := (L g).surjective w
    rw [iso,iso,(v t).h_P _ ((fil g t i u).mp hw)]⟩
  apply ContinuousLinearMap.ext
  exact fun z ↦ DFunLike.congr_fun (field_fixed A L μ hc e f d) z

private theorem finite_of_linear {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] [Group.FG P] (ρ : P →* (U ≃ₗ[ℂ] U)) {p : P} (hp : ρ p ≠ 1) :
    ∃ q : FiniteImage P, q.map p ≠ 1 := by
  let e := ((Matrix.GeneralLinearGroup.toLin' (Module.finBasis ℂ U)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ U)).symm
  have hfg : ρ.range.FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  let x := ρ.rangeRestrict p
  obtain ⟨q,hq⟩ := reduce_image ρ.range hfg e.toMonoidHom e.injective (k := fun _ : Unit ↦ 1)
    (fun _ _ ↦ x) 2 {x} (finite_singleton _)
  refine ⟨ofHom (q.map.comp ρ.rangeRestrict),ofHom_ne_one _ ?_⟩
  change q.map x ≠ 1
  intro he
  have ex : x = 1 := hq.distinguish 1 1 (mem_insert_of_mem _ (mem_singleton x))
    (mem_insert _ _) (by simp [he])
  exact hp (congrArg Subtype.val ex)
end Linear

section Germs
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {obs : π.An s₀ → Set (D.Domain b)}
    (H : ∀ x, Representative D b Γ hΓ obs x)

private def relabel (g : Γ) (d : Point (patch H) (branch H)) : Point (patch H) (branch H) :=
  letI := D.flagAction b Γ hΓ
  ⟨d.base,Germ.map (fun F ↦ g • F) d.germ,by
    obtain ⟨i,a,hi,ha⟩ := d.represented
    refine ⟨i,g*a,hi,?_⟩
    rw [ha,Germ.map_coe,Germ.coe_eq]
    exact Eventually.of_forall fun z ↦ (mul_smul g a ((H i).F z).val).symm⟩

private theorem relabel_eq (g : Γ) (i : π.An s₀) (a : Γ) (t : patch H i) :
    relabel H g (sectionAt _ _ i a t) = sectionAt _ _ i (g*a) t := by
  let := D.flagAction b Γ hΓ
  have he : (fun F ↦ g • F) ∘ branch H i a = branch H i (g*a) :=
    funext fun z ↦ (mul_smul g a ((H i).F z).val).symm
  simp only [relabel,sectionAt,Germ.map_coe,he]

private theorem continuous_relabel (g : Γ) : Continuous (relabel H g) := by
  refine continuous_def.mpr fun U hu ↦ LiftGerm.open_iff.mpr fun i a ↦ ?_
  rw [← preimage_comp, show relabel H g ∘ sectionAt _ _ i a = sectionAt _ _ i (g*a) from
    funext (relabel_eq H g i a)]
  exact LiftGerm.open_iff.mp hu _ _

private abbrev Fibre (x : π.An s₀) := ↥((Point.base : Point (patch H) (branch H) → π.An s₀) ⁻¹' {x})

private def act (x : π.An s₀) (g : Γ) (d : Fibre H x) : Fibre H x :=
  ⟨relabel H g d.val,d.property⟩

variable [Smooth π] [Countable Γ]

private theorem commute (x : π.An s₀) (γ : FundamentalGroup (π.An s₀) x) (g : Γ) (d : Fibre H x) :
    (covering H).monodromyPerm x γ (act H x g d) = act H x g ((covering H).monodromyPerm x γ d) := by
  let r : C(Point (patch H) (branch H),Point (patch H) (branch H)) :=
    ⟨relabel H g,continuous_relabel H g⟩
  apply (covering H).monodromy_eq_of_map_eq (((covering H).liftPathQuotient γ.toPath d).map r)
  rw [← Path.Homotopic.Quotient.map_comp]
  exact (covering H).map_liftPathQuotient γ.toPath d

/-- One common evaluation, not evaluation at the centre: distinct germs
may have identical values on the exceptional curve. -/
private theorem evaluation (x : π.An s₀) :
    letI := D.flagAction b Γ hΓ
    ∃ v : Fibre H x → Flag (D.model b), Function.Injective v ∧ ∀ g d, v (act H x g d) = g • v d := by
  let := D.flagAction b Γ hΓ
  obtain ⟨y,hy,sep⟩ := separating_point H x
  choose a ha using fun d : Fibre H x ↦ through H x d.val d.property
  let v (d : Fibre H x) := branch H x (a d) y
  refine ⟨v,?_,?_⟩
  · intro p q h
    have e := sep _ _ h
    apply Subtype.ext
    rw [← ha p,← ha q]
    apply sheet_inj x (a q)
    · exact ⟨mem H x,Germ.coe_eq.mpr (((op H x).eventually_mem (mem H x)).mono fun _ hx ↦ e hx)⟩
    · exact ⟨mem H x,rfl⟩
    · rfl
  intro g d
  let t : patch H x := ⟨x,mem H x⟩
  have he : sectionAt (patch H) (branch H) x (a (act H x g d)) t =
      sectionAt (patch H) (branch H) x (g*a d) t :=
    (ha _).trans ((congrArg (relabel H g) (ha d).symm).trans (relabel_eq H g x (a d) t))
  have : PreconnectedSpace (patch H x) := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponentIn
  have hsec (k : Γ) : Continuous (sectionAt (patch H) (branch H) x k) :=
    continuous_def.mpr fun _ hu ↦ LiftGerm.open_iff.mp hu _ _
  have eq := (covering H).eq_of_comp_eq (hsec (a (act H x g d))) (hsec (g*a d)) rfl t he
  have hy' := congrArg (fun p : Point (patch H) (branch H) ↦ p.germ.value) (congrFun eq ⟨y,hy⟩)
  exact hy'.trans (mul_smul g (a d) ((H x).F y).val)

/-- Pointwise finite detection for the actual covering of germs, even if its
fibres or the stabilizers of the prescribed action are infinite. -/
theorem finite_detector (x : π.An s₀) [Group.FG (FundamentalGroup (π.An s₀) x)]
    (γ : FundamentalGroup (π.An s₀) x) (d : (Point.base : Point (patch H) (branch H) → π.An s₀) ⁻¹' {x})
    (hm : (covering H).monodromyPerm x γ d ≠ d) :
    ∃ q : FiniteImage (FundamentalGroup (π.An s₀) x), q.map γ ≠ 1 := by
  let := D.flagAction b Γ hΓ
  let o : Fibre H x := ⟨sectionAt (patch H) (branch H) x 1 ⟨x,mem H x⟩,rfl⟩
  have ht : ∀ t : Fibre H x, ∃ g, act H x g o = t := by
    intro t
    obtain ⟨g,hg⟩ := through H x t.val t.property
    exact ⟨g,Subtype.ext ((relabel_eq H g x 1 ⟨x,mem H x⟩).trans (by rwa [mul_one]))⟩
  obtain ⟨v,hv,he⟩ := evaluation H x
  let L : Γ → V ≃ₗ[ℂ] V := complexRep b Γ
  have := fields_fd (act H x) L o ht
  apply finite_of_linear (linearize (act H x) L ((covering H).monodromyPerm x) (commute H x))
  apply detects_flag _ _ _ v hv _ _ _ hm
  · exact iso_of_polarization b D.Q (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ)
  · intro g t i w
    rw [he]
    exact D.mem_flagAction b Γ hΓ g (v t) i w

/-- A single finite quotient of the ambient fundamental group sees a loop
from the exceptional fibre. No residual finiteness assumption on π₁. -/
theorem detected_loop {S : Set (π.An s₀)} (no : ¬ NodeCharts.LiftsLoops H S)
    (a : S) [Group.FG (FundamentalGroup (π.An s₀) a.val)] :
    ∃ (q : FiniteImage (FundamentalGroup (π.An s₀) a.val)) (γ : FundamentalGroup S a),
      q.map (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(S,π.An s₀)) a γ) ≠ 1 := by
  let j : C(S,π.An s₀) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨z,hz⟩ := NodeCharts.onto H a.val
  let d : Fibre H a.val := ⟨z,hz⟩
  by_contra h
  apply no
  refine ⟨a,z,hz,?_⟩
  rw [range_eq_stabilizer (covering H) d]
  rintro _ ⟨γ,rfl⟩
  change (covering H).monodromyPerm a.val (FundamentalGroup.map j a γ) d = d
  by_contra hm
  obtain ⟨q,hq⟩ := finite_detector H a.val _ d hm
  exact h ⟨q,γ,hq⟩
end Germs
end Positive.TheoremSix.Isolated.Normal50
end
