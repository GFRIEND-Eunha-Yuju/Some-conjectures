import SixContinuationReduction
import OAI.NumberTheory.Transcendence.Geo.An.StalkFlat
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Normality descent for the isolated test of §6

The ring used by `FiniteProjection.extend` is the image of restriction to the
actual point set. It is a Noetherian local ring even before knowing that it is a
normal domain. Descend both properties from its maximal-ideal completion.

For the algebraic route we compare the two completions, then use Weierstrass
division and the projection sheets to identify the analytic stalk with the
image ring. A finite algebraic projection compatible with the sheets supplies
the necessary equations for a specified closed embedding. No assertion of
normality ascending to the algebraic completion is made here.
-/

noncomputable section
open IsLocalRing AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.PathGeneration Positive.Active Topology Filter

namespace Q478.Res.Glue

/-- Normality descends along a faithfully flat extension into a normal domain.
An integral fraction lands in `B`; contraction of its denominator ideal puts it in `A`. -/
theorem normal_of_faithfullyFlat (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsDomain B] [IsIntegrallyClosed B] :
    IsDomain A ∧ IsIntegrallyClosed A := by
  have inj := FaithfulSMul.algebraMap_injective A B
  have : IsDomain A := inj.isDomain _
  refine ⟨inferInstance, (isIntegrallyClosed_iff (FractionRing A)).mpr ?_⟩
  intro x hx
  let K := FractionRing B
  let g : FractionRing A →ₐ[A] K := IsFractionRing.liftAlgHom (g := Algebra.ofId A K)
    (FaithfulSMul.algebraMap_injective A K)
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((hx.map g).tower_top (A := B))
  obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors A) x
  change x * algebraMap A (FractionRing A) d.val = algebraMap A (FractionRing A) a at hd
  have hdiv : algebraMap A B d.val ∣ algebraMap A B a := by
    refine ⟨c, (IsFractionRing.injective B K) ?_⟩
    have h := congrArg g hd
    rw [map_mul, g.commutes, g.commutes, ← hc, IsScalarTower.algebraMap_apply A B K,
      IsScalarTower.algebraMap_apply A B K, ← map_mul] at h
    rw [mul_comm, h]
  have hdvd : d.val ∣ a := by
    rw [← Ideal.mem_span_singleton,
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span {d.val}),
      Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact hdiv
  obtain ⟨b, hb⟩ := hdvd
  refine ⟨b, (IsLocalization.map_units (FractionRing A) d).mul_right_cancel ?_⟩
  rw [hd, hb, map_mul, mul_comm]

/-- Completion at the closed point of a local ring. -/
abbrev localCompletion (A : Type*) [CommRing A] [IsLocalRing A] :=
  AdicCompletion (maximalIdeal A) A

/-- No domain or reducedness hypothesis is needed on the original local ring. -/
theorem normal_of_completion (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain (localCompletion A)] [IsIntegrallyClosed (localCompletion A)] :
    IsDomain A ∧ IsIntegrallyClosed A := by
  have : Module.FaithfullyFlat A (localCompletion A) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact normal_of_faithfullyFlat A (localCompletion A)

section FormalComparison

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Lift a residue class one order at a time. At order `n` each coefficient of a
linear combination of generators of `J ^ n` can be replaced modulo `J`. -/
private theorem approximate_pow (f : A →+* B) (I : Ideal A) (J : Ideal B)
    (hm : I.map f = J) (h₁ : ∀ b, ∃ a, b - f a ∈ J) (n : ℕ) (b : B) :
    ∃ a, b - f a ∈ J ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    have he : (I ^ n).map f = J ^ n := by rw [Ideal.map_pow, hm]
    have step (z : B) (hz : z ∈ (I ^ n).map f) : ∃ c, z - f c ∈ J ^ (n + 1) := by
      change z ∈ Submodule.span B (f '' (↑(I ^ n) : Set A)) at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨r, _, rfl⟩ := hz
        exact ⟨r, by simp⟩
      | zero => exact ⟨0, by simp⟩
      | add u v _ _ hu hv =>
        obtain ⟨c, hc⟩ := hu
        obtain ⟨d, hd⟩ := hv
        exact ⟨c + d, by rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ hc hd⟩
      | smul t z hz ih =>
        obtain ⟨s, hs⟩ := h₁ t
        obtain ⟨c, hc⟩ := ih
        have hz' : z ∈ J ^ n := he ▸ (show z ∈ (I ^ n).map f from hz)
        refine ⟨s * c, ?_⟩
        rw [smul_eq_mul, map_mul, show t * z - f s * f c =
          (t - f s) * z + f s * (z - f c) by ring]
        exact Ideal.add_mem _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hs hz')
          (Ideal.mul_mem_left _ _ hc)
    obtain ⟨c, hc⟩ := step (b - f a) (he.symm ▸ ha)
    exact ⟨a + c, by rw [map_add, ← sub_sub]; exact hc⟩

open AdicCompletion in
private theorem completionMap (I : Ideal A) (J : Ideal B)
    (q : ∀ n : ℕ, A ⧸ I ^ n →+* B ⧸ J ^ n)
    (hc : ∀ {m n : ℕ} (h : m ≤ n) (z : A ⧸ I ^ n),
      Ideal.Quotient.factorPow J h (q n z) = q m (Ideal.Quotient.factorPow I h z)) :
    ∃ F : AdicCompletion I A →+* AdicCompletion J B,
      ∀ n x, evalₐ J n (F x) = q n (evalₐ I n x) := by
  let t (n : ℕ) := (q n).comp (evalₐ I n).toRingHom
  have ht {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow J h).comp (t n) = t m := by
    apply RingHom.ext
    intro x
    obtain ⟨r, rfl⟩ := mk_surjective I A x
    change Ideal.Quotient.factorPow J h (q n (evalₐ I n (mk I A r))) = q m (evalₐ I m _)
    rw [hc, evalₐ_mk, evalₐ_mk]
    exact congrArg (q m) (AdicCompletion.Ideal.mk_eq_mk I h r)
  exact ⟨liftRingHom J t ht, evalₐ_liftRingHom J t ht⟩

/-- A faithfully flat morphism with unchanged residue ring and extended defining ideal
induces an isomorphism on completions, compatible with the original ring map. -/
theorem completionEquiv_of_faithfullyFlat (f : A →+* B) (hf : f.FaithfullyFlat)
    (I : Ideal A) (J : Ideal B) (hm : I.map f = J) (h₁ : ∀ b, ∃ a, b - f a ∈ J) :
    ∃ e : AdicCompletion I A ≃+* AdicCompletion J B,
      ∀ a, e (AdicCompletion.of I A a) = AdicCompletion.of J B (f a) := by
  have jets (n : ℕ) : ∃ e : A ⧸ I ^ n ≃+* B ⧸ J ^ n,
      ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := by
    let := f.toAlgebra
    have : Module.FaithfullyFlat A B := hf
    have h : Ideal.comap f (J ^ n) = I ^ n := by
      rw [← hm, ← Ideal.map_pow]
      exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (I ^ n)
    let g := Ideal.quotientMap (J ^ n) f h.ge
    have hg : Function.Bijective g := by
      constructor
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk (J ^ n) (f a) = Ideal.Quotient.mk (J ^ n) (f b) at hxy
        rw [Ideal.Quotient.eq, ← map_sub] at hxy
        exact Ideal.Quotient.eq.mpr (h ▸ (show a - b ∈ Ideal.comap f (J ^ n) from hxy))
      · intro y
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, ha⟩ := approximate_pow f I J hm h₁ n b
        exact ⟨Ideal.Quotient.mk _ a, (Ideal.Quotient.eq.mpr ha).symm⟩
    exact ⟨RingEquiv.ofBijective g hg, fun _ ↦ rfl⟩
  choose e he using jets
  have compat {m n : ℕ} (h : m ≤ n) (z : A ⧸ I ^ n) :
      Ideal.Quotient.factorPow J h (e n z) = e m (Ideal.Quotient.factorPow I h z) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [he]
    exact (he m a).symm
  obtain ⟨F, hF⟩ := completionMap I J (fun n ↦ (e n).toRingHom) compat
  obtain ⟨G, hG⟩ := completionMap J I (fun n ↦ (e n).symm.toRingHom) (by
    intro m n h z
    apply (e m).injective
    simpa using (compat h ((e n).symm z)).symm)
  have hl : Function.LeftInverse G F := fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
    rw [hG, hF]; simp
  have hr : Function.RightInverse G F := fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
    rw [hF, hG]; simp
  refine ⟨RingEquiv.ofBijective F ⟨hl.injective, hr.surjective⟩, fun a ↦ ?_⟩
  change F (AdicCompletion.of I A a) = _
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [hF, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  exact he n a

end FormalComparison

local notation "s₀" => Sp.pt (RingHom.id ℂ)
local notation "Caff" n:max => 𝔸(Fin n; Sp ℂ)
local notation "E₀" n:max => AffineSpace.anHomeomorph (Fin n) s₀

section AffineGerms
variable {m k : ℕ}

private def evalSec (c : Γ(Caff m, ⊤)) (z : Cn m) :=
  ((E₀ m).symm z).val.eval ((Caff m).rawOf ⊤ c)

private theorem holAt_evalSec (c : Γ(Caff m, ⊤)) (z : Cn m) : HolAt (evalSec c) z :=
  (Scheme.Hom.regAt_eval (π := (Caff m ↘ Sp ℂ)) (s := s₀) (x := (E₀ m).symm z)
    ((Caff m).regOn_rawOf ⊤ c _ trivial)).comp (AffineSpace.regAt_anHomeomorph_symm s₀ z)

/-- Germ of an algebraic section in the usual complex coordinates. -/
def affGerm (z : Cn m) : Γ(Caff m, ⊤) →+* HolOs z :=
  let ρ := (Caff m ↘ Sp ℂ)
  let x := (E₀ m).symm z
  (HolOs.pull (E₀ m).symm (AffineSpace.regAt_anHomeomorph_symm s₀ z)).toRingHom.comp
    ((ρ.anHolOs x).toRingHom.comp ((ρ.anOs x).comp ((Caff m).germOs ⊤ x.val.support trivial)))

private theorem affGerm_apply (z : Cn m) (c : Γ(Caff m, ⊤)) :
    affGerm z c = holGerm z (evalSec c) := by
  let ρ := (Caff m ↘ Sp ℂ)
  let x := (E₀ m).symm z
  have h : (Caff m).RegAt x.val.support ((Caff m).rawOf ⊤ c) :=
    (Caff m).regOn_rawOf ⊤ c _ trivial
  change HolOs.pull (E₀ m).symm (AffineSpace.regAt_anHomeomorph_symm s₀ z)
    (ρ.anHolOs x (ρ.anOs x ((Caff m).germOs ⊤ x.val.support trivial c))) = _
  erw [← (Caff m).rawOf_apply (U := ⊤) c (x := x.val.support) trivial]
  have hh := ρ.anHolOs_anRaw (x := x) h
  erw [hh, HolOs.pull_holGerm _ _ (Scheme.Hom.regAt_eval (π := ρ) (s := s₀) (x := x) h)]
  rfl

theorem affGerm_coord (z : Cn m) (i : Fin m) :
    affGerm z (AffineSpace.coord (Sp ℂ) i) = HolOs.coord z i := by
  rw [affGerm_apply]
  apply congrArg (holGerm z)
  funext v
  exact (AffineSpace.eval_raw ((E₀ m).symm v).val i).trans (congrFun ((E₀ m).apply_symm_apply v) i)

private theorem affGerm_pull (q : Caff m ⟶ Caff k)
    (hq : q ≫ (Caff k ↘ Sp ℂ) = (Caff m ↘ Sp ℂ))
    (b : Cn m → Cn k) {y : Cn m} (hb : HolAt b y)
    (hw : b =ᶠ[𝓝 y] (E₀ k) ∘ q.an hq ∘ (E₀ m).symm) (c : Γ(Caff k, ⊤)) :
    HolOs.pull b hb (affGerm (b y) c) = affGerm y (q.appTop c) := by
  rw [affGerm_apply, affGerm_apply, HolOs.pull_holGerm _ _ (holAt_evalSec _ _)]
  apply holGerm_congr
  filter_upwards [hw] with z hz
  have h : (E₀ k).symm (b z) = q.an hq ((E₀ m).symm z) := by
    rw [hz]
    exact (E₀ k).symm_apply_apply _
  simp only [Function.comp_apply, evalSec, h]
  change (q.pt ((E₀ m).symm z).val).eval _ = _
  rw [Scheme.pt.eval_pt]
  apply congrArg (Scheme.pt.eval _)
  funext v
  rw [Scheme.Hom.rawMap_apply, Scheme.rawOf_apply _ c trivial,
    (Caff m).rawOf_apply (U := ⊤) (q.appTop c) (x := v) trivial]
  exact q.mapOs_germOs ⊤ _ trivial c

end AffineGerms

section Analytification

variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) (x : π.An (Sp.pt (.id ℂ)))

private theorem anOs_constants (c : ℂ) : ∃ a, π.anOs x a = algebraMap ℂ _ c := by
  let s := Sp.pt (.id ℂ)
  refine ⟨π.baseOs x (Sp.raw c s.support), ?_⟩
  rw [π.anOs_base]
  have he : s.evalOs (Sp.raw c s.support) = c := by
    change s.eval (Sp.raw c) = c
    rw [Sp.eval_raw]
    unfold s
    rw [Sp.toRingHom_pt]
    rfl
  rw [he]

/-- The closed fibre of analytification over a complex point has no extra infinitesimals.
Modulo the extended ideal, the quotient map and evaluation at the point agree on the
algebraic generators. The universal property of `AOs` makes them equal. -/
theorem anOs_maximalIdeal_eq :
    (maximalIdeal (X.Os x.val.support)).map (π.anOs x) = maximalIdeal (π.AOs x) := by
  let I := (maximalIdeal (X.Os x.val.support)).map (π.anOs x)
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    (map_maximalIdeal_le (π.anOs x))
  obtain ⟨inst, φ, hφ⟩ := HolRing.quotient I hI
  have eq : φ = (HolRing.initial _).comp (HolRing.residue _) := by
    apply π.AOs_ext x
    intro a
    rw [HolRing.Hom.comp_apply, HolRing.initial_apply, HolRing.residue_apply]
    obtain ⟨b, hb⟩ := anOs_constants π x (HolRing.value (π.anOs x a))
    have hz : a - b ∈ maximalIdeal (X.Os x.val.support) := by
      change ¬IsUnit (a - b)
      intro hu
      have hn := (hu.map (π.anOs x)).map HolRing.value
      rw [map_sub, hb, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self] at hn
      exact not_isUnit_zero hn
    have hc : φ (π.anOs x a) = φ (π.anOs x b) := by
      rw [hφ, hφ]
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      exact Ideal.mem_map_of_mem _ hz
    rw [hc, hb, AlgHomClass.commutes]
  refine le_antisymm (map_maximalIdeal_le _) ?_
  intro z hz
  have hv : HolRing.value z = 0 := not_ne_iff.mp fun h ↦ hz (HolRing.isUnit_iff.mpr h)
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change (Ideal.Quotient.mkₐ ℂ I) z = 0
  rw [← hφ, eq, HolRing.Hom.comp_apply, HolRing.residue_apply, hv, map_zero]

/-- Formal comparison at a complex point, including singular points. The analytic
stalk here is `AOs`, not its image in the ring of germs of scalar functions. -/
theorem anOs_completionEquiv [LocallyOfFiniteType π] :
    ∃ e : localCompletion (X.Os x.val.support) ≃+* localCompletion (π.AOs x),
      ∀ a, e (AdicCompletion.of _ _ a) = AdicCompletion.of _ _ (π.anOs x a) := by
  apply completionEquiv_of_faithfullyFlat (π.anOs x) (π.faithfullyFlat_anOs x) _ _
    (anOs_maximalIdeal_eq π x)
  intro b
  obtain ⟨a, ha⟩ := anOs_constants π x (HolRing.value b)
  refine ⟨a, ?_⟩
  change ¬IsUnit (b - π.anOs x a)
  rw [HolRing.isUnit_iff, ha, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  simp

/-- Normality of the completed *algebraic* stalk suffices for the analytic stalk. -/
theorem normal_AOs_of_algebraicCompletion [LocallyOfFiniteType π]
    (hn : IsDomain (localCompletion (X.Os x.val.support)) ∧
      IsIntegrallyClosed (localCompletion (X.Os x.val.support))) :
    IsDomain (π.AOs x) ∧ IsIntegrallyClosed (π.AOs x) := by
  obtain ⟨e, _⟩ := anOs_completionEquiv π x
  obtain ⟨_, _⟩ := hn
  have : IsDomain (localCompletion (π.AOs x)) := e.symm.injective.isDomain _
  have : IsIntegrallyClosed (localCompletion (π.AOs x)) := IsIntegrallyClosed.of_equiv e
  have := π.noetherian_AOs x
  exact normal_of_completion (π.AOs x)

/-- A closed affine embedding gives an actual presentation, even at singular points.
No injectivity of evaluation on the source scheme is used. -/
theorem anHolOs_presentation {m : ℕ} (t : X ⟶ 𝔸(Fin m; Sp ℂ)) [IsClosedImmersion t]
    (ht : t ≫ (𝔸(Fin m; Sp ℂ) ↘ Sp ℂ) = π) :
    let s := Sp.pt (.id ℂ)
    let E := AffineSpace.anHomeomorph (Fin m) s
    let he : HolAt (E ∘ t.an ht) x := (AffineSpace.regAt_anHomeomorph _).comp (t.regAt_an ht x)
    ∃ Φ : HolRing.Hom (HolOs (E (t.an ht x))) (π.AOs x),
      Function.Surjective Φ ∧ (π.anHolOs x).comp Φ = HolOs.pull (E ∘ t.an ht) he ∧
      ∀ c : Γ(Caff m, ⊤), Φ (affGerm _ c) =
        π.anOs x (X.germOs ⊤ x.val.support trivial (t.appTop c)) := by
  intro s E he
  let ρ := (𝔸(Fin m; Sp ℂ) ↘ Sp ℂ)
  have ht' : HolAt (t.an ht) x := t.regAt_an ht x
  have hE : HolIsoAt E (t.an ht x) := HolIsoAt.ofHomeomorph E
    (AffineSpace.regAt_anHomeomorph _) (AffineSpace.regAt_anHomeomorph_symm s _)
  have hs := t.anMapOs_surjective ht x (t.stalkMap_surjective _)
  have eq (u : ρ.AOs (t.an ht x)) : π.anHolOs x (t.anMapOs ht x u) =
      HolOs.pull _ ht' (ρ.anHolOs _ u) :=
    DFunLike.congr_fun (t.anHolOs_naturality (𝟙 _) (ht.trans (Category.comp_id _).symm)
      (Scheme.pt.pt_id _) x) u
  let a := ρ.anHolOs (t.an ht x)
  have ha : Function.Bijective a := ρ.bijective_anHolOs _
  refine ⟨(t.anMapOs ht x).comp ((a.inv ha).comp (HolOs.pull E hE.holAt)),
    hs.comp ((a.bijective_inv ha).surjective.comp hE.bijective_pull.surjective), ?_, ?_⟩
  · apply HolRing.Hom.ext
    intro v
    exact (eq _).trans ((congrArg (HolOs.pull _ ht') (a.apply_inv ha _)).trans
      (HolOs.pull_comp _ ht' _ hE.holAt v).symm)
  intro c
  let z := t.an ht x
  have hc : HolOs.pull E hE.holAt (affGerm (E z) c) =
      a (ρ.anOs z ((Caff m).germOs ⊤ z.val.support trivial c)) := by
    rw [affGerm_apply, HolOs.pull_holGerm _ _ (holAt_evalSec _ _)]
    erw [← (Caff m).rawOf_apply (U := ⊤) c (x := z.val.support) trivial]
    have h := ρ.anHolOs_anRaw (x := z) ((Caff m).regOn_rawOf ⊤ c _ trivial)
    refine Eq.trans ?_ h.symm
    apply congrArg (holGerm z)
    funext v
    simp only [Function.comp_apply, evalSec, E, s, Homeomorph.symm_apply_apply]
  simp only [HolRing.Hom.comp_apply]
  rw [hc, a.inv_apply, t.anMapOs_anOs]
  exact congrArg (π.anOs x) (t.mapOs_germOs ⊤ _ trivial _)

end Analytification

variable {m : ℕ} {T : Type} [TopologicalSpace T] {e : T → Cn m} {x : T}

/-- Restriction is surjective onto the image ring, so its locality descends as well. -/
theorem local_ambientRing (he : ContinuousAt e x) : IsLocalRing (ambientRing he) :=
  IsLocalRing.of_surjective' (restrictGerm he).rangeRestrict
    (restrictGerm he).rangeRestrict_surjective

attribute [local instance] local_ambientRing noetherian_ambientRing

/-- The formal germ of the very ring used in `remove_denominator`. -/
abbrev ambientCompletion (he : ContinuousAt e x) := localCompletion (ambientRing he)

/-- Recover both normality inputs of scalar extension from a single formal germ. -/
theorem normal_ambientRing_of_completion (he : ContinuousAt e x)
    (hn : IsDomain (ambientCompletion he) ∧ IsIntegrallyClosed (ambientCompletion he)) :
    IsDomain (ambientRing he) ∧ IsIntegrallyClosed (ambientRing he) := by
  obtain ⟨_, _⟩ := hn
  exact normal_of_completion (ambientRing he)

/-- Projection data remain geometric; there is no function extension hypothesis. -/
theorem normalProjectionAt_of_completion (he : Continuous e) (R : Set T) (x : T)
    (hn : IsDomain (ambientCompletion (he.continuousAt (x := x))) ∧
      IsIntegrallyClosed (ambientCompletion (he.continuousAt (x := x))))
    (hp : ∃ k d, Nonempty (FiniteProjection e R x k d)) : NormalProjectionAt he R x := by
  obtain ⟨hd, hi⟩ := normal_ambientRing_of_completion he.continuousAt hn
  exact ⟨hd, hi, hp⟩

section CoordinateIntegrality

variable {k : ℕ} {y : Cn m} {q : Cn m → Cn k} {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]

/-- Turn a monic relation into a Weierstrass divisor. Its specialization remains
monic, so its order at zero is finite. The relation is in the presented ring,
not just on the set of points. -/
private theorem coordinate_equation (hq : HolAt q y) (Φ : HolRing.Hom (HolOs y) A)
    {u : Cn m → ℂ} (hu : HolAt u y)
    (hi : (Φ.comp (HolOs.pull q hq)).toRingHom.IsIntegralElem (Φ (holGerm y u))) :
    ∃ (f : Cn k × ℂ → ℂ) (n : ℕ), AnalyticAt ℂ f (q y, 0) ∧
      analyticOrderAt (fun z ↦ f (q y, z)) 0 = n ∧
      Φ (holGerm y (fun w ↦ f (q w, u w))) = 0 := by
  obtain ⟨P, hP, hz⟩ := hi
  let N := P.natDegree + 1
  let c (i : Fin N) := P.coeff i.val
  let f (z : Cn k × ℂ) := ∑ i : Fin N, (c i).rep z.1 * z.2 ^ i.val
  have hf : AnalyticAt ℂ f (q y, 0) := by
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := (q y, (0 : ℂ)))
      (f := fun (i : Fin N) (z : Cn k × ℂ) ↦ (c i).rep z.1 * z.2 ^ i.val)
      Finset.univ (fun i _ ↦ ((c i).holAt_rep.analyticAt.comp (f := Prod.fst) analyticAt_fst).mul
        (analyticAt_snd.pow i.val))
    exact h.congr (.of_forall fun z ↦ by simp only [f, Finset.sum_apply])
  have hfin : analyticOrderAt (fun z ↦ f (q y,z)) 0 ≠ ⊤ := by
    intro he
    let v : HolOs (q y) →+* ℂ := HolRing.value.toRingHom
    apply (hP.map v).ne_zero
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply infinite_of_mem_nhds (0 : ℂ)
    filter_upwards [analyticOrderAt_eq_top.mp he] with z h
    change (P.map v).eval z = 0
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.sum_range]
    simp only [f, HolOs.rep_self] at h
    exact h
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨f,n,hf,hn.symm,?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range] at hz
  have hr (i : Fin N) := ((c i).holAt_rep.comp hq).mul (hu.pow i.val)
  change Φ (holGerm y (fun w ↦ ∑ i : Fin N, ((c i).rep ∘ q) w * u w ^ i.val)) = 0
  rw [holGerm_sum hr, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hz
  rw [holGerm_mul ((c i).holAt_rep.comp hq) (hu.pow _), holGerm_pow hu,
    ← HolOs.pull_holGerm q hq (c i).holAt_rep, HolOs.holGerm_rep, map_mul, map_pow]
  rfl

/-- Divide out one centered integral coordinate at a time, keeping all the
remaining coordinates and the base as analytic parameters. -/
private theorem integral_substitution (hq : HolAt q y) (Φ : HolRing.Hom (HolOs y) A)
    {n : ℕ} (u : Fin n → Cn m → ℂ) (hu : ∀ i, HolAt (u i) y) (hz : ∀ i, u i y = 0)
    (hi : ∀ i, (Φ.comp (HolOs.pull q hq)).toRingHom.IsIntegralElem (Φ (holGerm y (u i))))
    {g : Cn k × Cn n → ℂ} (hg : AnalyticAt ℂ g (q y, 0)) :
    (Φ.comp (HolOs.pull q hq)).toRingHom.IsIntegralElem
      (Φ (holGerm y (fun z ↦ g (q z, fun i ↦ u i z)))) := by
  let ρ := (Φ.comp (HolOs.pull q hq)).toRingHom
  let := ρ.toAlgebra
  induction n with
  | zero =>
    let r : Cn k → ℂ := fun b ↦ g (b, 0)
    have hr : HolAt r (q y) := holAt_iff.mpr (hg.comp (f := fun b ↦ (b, 0))
      (analyticAt_id.prod analyticAt_const))
    have h : (fun z ↦ g (q z, fun i ↦ u i z)) = r ∘ q := by
      funext z
      exact congrArg (fun a ↦ g (q z, a)) (Subsingleton.elim _ _)
    rw [h, ← HolOs.pull_holGerm q hq hr]
    exact isIntegral_algebraMap (R := HolOs (q y)) (A := A) (x := holGerm _ r)
  | succ n ih =>
    obtain ⟨f, d, hf, hd, hrel⟩ := coordinate_equation hq Φ (hu 0) (hi 0)
    let b : Cn k × Cn n := (q y, 0)
    let F (z : (Cn k × Cn n) × ℂ) := f (z.1.1, z.2)
    let G (z : (Cn k × Cn n) × ℂ) := g (z.1.1, Fin.cons z.2 z.1.2)
    have hp : AnalyticAt ℂ (fun z : (Cn k × Cn n) × ℂ ↦ z.1.1) (b, 0) :=
      analyticAt_fst.comp analyticAt_fst
    have hF : AnalyticAt ℂ F (b, 0) := hf.comp_of_eq (hp.prod analyticAt_snd) rfl
    have hc : AnalyticAt ℂ (fun z : (Cn k × Cn n) × ℂ ↦ (Fin.cons z.2 z.1.2 : Cn (n+1)))
        (b, 0) := by
      apply analyticAt_pi_iff.mpr
      intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact analyticAt_snd
      | succ i =>
        simp only [Fin.cons_succ]
        exact (HolRing.analyticAt_coord i).comp (analyticAt_snd.comp analyticAt_fst)
    have hG : AnalyticAt ℂ G (b, 0) := by
      apply hg.comp_of_eq (hp.prod hc)
      refine Prod.ext rfl ?_
      funext i
      cases i using Fin.cases <;> simp [b]
    obtain ⟨v, r, hv, hr, heq⟩ := weierstrass_division (n := d) hF hG hd
    let w (z : Cn m) : Cn k × Cn n := (q z, fun i ↦ u i.succ z)
    let L (z : Cn m) := (w z, u 0 z)
    have hw : AnalyticAt ℂ w y := hq.analyticAt.prod (AnalyticAt.pi fun i ↦ (hu i.succ).analyticAt)
    have hw0 : w y = b := Prod.ext rfl (funext fun i ↦ hz i.succ)
    have hL : AnalyticAt ℂ L y := hw.prod (hu 0).analyticAt
    have hL0 : L y = (b, 0) := Prod.ext hw0 (hz 0)
    have hvr : HolAt (v ∘ L) y := holAt_iff.mpr (hv.comp_of_eq hL hL0)
    have hfr : HolAt (F ∘ L) y := holAt_iff.mpr (hF.comp_of_eq hL hL0)
    have hri (i) : HolAt (r i ∘ w) y := holAt_iff.mpr ((hr i).comp_of_eq hw hw0)
    have hs (i : Fin d) := (hri i).mul ((hu 0).pow i.val)
    have he : (fun z ↦ g (q z, fun i ↦ u i z)) =ᶠ[𝓝 y] fun z ↦
        (F ∘ L) z * (v ∘ L) z + ∑ i : Fin d, (r i ∘ w) z * u 0 z ^ i.val := by
      have ht : Tendsto L (𝓝 y) (𝓝 (b,0)) := hL0 ▸ hL.continuousAt.tendsto
      filter_upwards [ht.eventually heq] with z h
      have hcons : (Fin.cons (u 0 z) (fun i : Fin n ↦ u i.succ z) : Cn (n+1)) =
          fun i ↦ u i z := Fin.cons_self_tail (fun i ↦ u i z)
      change g (q z, Fin.cons (u 0 z) (fun i : Fin n ↦ u i.succ z)) = _ at h
      rw [hcons] at h
      exact h
    have hzero : Φ (holGerm y (F ∘ L)) = 0 := hrel
    rw [holGerm_congr he, holGerm_add (hfr.mul hvr) (RegAt.sum (fun i _ ↦ hs i)),
      holGerm_mul hfr hvr, holGerm_sum hs, map_add, map_mul, hzero, zero_mul, zero_add, map_sum]
    apply IsIntegral.sum (R := HolOs (q y))
    intro i _
    rw [holGerm_mul (hri i) ((hu 0).pow _), holGerm_pow (hu 0), map_mul, map_pow]
    have ha : _root_.IsIntegral (HolOs (q y)) (Φ (holGerm y (r i ∘ w))) :=
      ih (fun j ↦ u j.succ) (fun j ↦ hu _) (fun j ↦ hz _) (fun j ↦ hi _) (hr i)
    have hb : _root_.IsIntegral (HolOs (q y)) (Φ (holGerm y (u 0))) := hi 0
    exact ha.mul (hb.pow _)

/-- For a quotient of an analytic ambient stalk, it suffices to check monic
relations on the finitely many coordinate germs, rather than on all functions. -/
theorem integral_of_coordinates (hq : HolAt q y) (Φ : HolRing.Hom (HolOs y) A)
    (hs : Function.Surjective Φ)
    (hi : ∀ i, (Φ.comp (HolOs.pull q hq)).toRingHom.IsIntegralElem (Φ (HolOs.coord y i))) :
    (Φ.comp (HolOs.pull q hq)).toRingHom.IsIntegral := by
  let ρ := (Φ.comp (HolOs.pull q hq)).toRingHom
  let := ρ.toAlgebra
  let u (i : Fin m) (z : Cn m) := z i - y i
  have hu (i) : HolAt (u i) y := (regAt_apply i).sub regAt_const
  have hi' (i) : ρ.IsIntegralElem (Φ (holGerm y (u i))) := by
    have h : _root_.IsIntegral (HolOs (q y)) (Φ (HolOs.coord y i)) := hi i
    have hc : _root_.IsIntegral (HolOs (q y)) (Φ (holGerm y (fun _ ↦ y i))) := by
      change _root_.IsIntegral (HolOs (q y)) (Φ (holGerm y ((fun _ : Cn k ↦ y i) ∘ q)))
      rw [← HolOs.pull_holGerm q hq (p := fun _ ↦ y i) regAt_const]
      exact isIntegral_algebraMap (R := HolOs (q y)) (A := A) (x := holGerm _ (fun _ ↦ y i))
    unfold u
    rw [holGerm_sub (regAt_apply i) regAt_const, map_sub]
    exact h.sub hc
  intro a
  obtain ⟨v,rfl⟩ := hs a
  let g (z : Cn k × Cn m) := v.rep (z.2 + y)
  have hg : AnalyticAt ℂ g (q y, 0) := v.holAt_rep.analyticAt.comp_of_eq
    (analyticAt_snd.add analyticAt_const) (zero_add y)
  have h := integral_substitution hq Φ u hu (fun i ↦ sub_self _) hi' hg
  have he : (fun z ↦ g (q z, fun i ↦ u i z)) = v.rep := by
    funext z
    exact congrArg v.rep (sub_add_cancel z y)
  rwa [he, HolOs.holGerm_rep] at h

end CoordinateIntegrality

section Projection

variable [Plots T] {k d : ℕ} {R : Set T}

/-- The sheets force injectivity of pullback from the base, including across the cut.
The number of sheets is not assumed positive: it follows from density and coverage. -/
theorem FiniteProjection.injective_base_pull (p : FiniteProjection e R x k d) (he : HolAt e x) :
    Function.Injective (HolOs.pull (p.base ∘ e) ((holAt_iff.mpr p.baseHol).comp he)) := by
  let b := (p.base ∘ e) x
  have hb := p.baseHol.continuousAt.comp he.continuousAt
  have hfreq : ∃ᶠ y in 𝓝 b, p.cut y ≠ 0 := by
    intro h
    apply mem_closure_iff_frequently.mp p.dense.self_of_nhds
    exact hb.tendsto.eventually h
  have hd : Nonempty (Fin d) := by
    obtain ⟨z,hz,hcov⟩ := ((mem_closure_iff_frequently.mp p.dense.self_of_nhds).and_eventually
      p.covers).exists
    exact ⟨(hcov hz).choose⟩
  obtain ⟨i⟩ := hd
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
  have hz : ∀ᶠ z in 𝓝 x, a.rep (p.base (e z)) = 0 := by
    have h := HolOs.rep_pull (p.base ∘ e) ((holAt_iff.mpr p.baseHol).comp he) a
    filter_upwards [h, (HolOs.eq_zero_iff _).mp ha] with z h1 h2
    exact h1.symm.trans h2
  have hc : HolAt p.cut b := holAt_iff.mpr p.cutHol
  have hm : holGerm b p.cut * a = 0 := by
    have hh := holGerm_mul hc a.holAt_rep
    rw [a.holGerm_rep] at hh
    rw [← hh, holGerm_eq_zero_iff (hc.mul a.holAt_rep)]
    filter_upwards [p.regular, p.shrink _ hz] with y hy hs
    by_cases h : p.cut y = 0
    · rw [h, zero_mul]
    · have hx : a.rep (p.base (e (p.sheet y i))) = 0 := hs h i
      rw [((hy h).1 i).2] at hx
      exact mul_eq_zero_of_right _ hx
  exact (mul_eq_zero.mp hm).resolve_left fun h ↦ hfreq (by simpa using (holGerm_eq_zero_iff hc).mp h)

/-- If evaluation on a presented stalk is injective, the actual image ring in
`ResolutionNormal` is exactly the presented ring. -/
theorem ambientRing_equiv_of_presentation (he : HolAt e x)
    {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
    (Φ : HolRing.Hom (HolOs (e x)) A) (ev : HolRing.Hom A (HolOs x))
    (hs : Function.Surjective Φ) (hw : ev.comp Φ = HolOs.pull e he)
    (hi : Function.Injective ev) : Nonempty (ambientRing he.continuousAt ≃+* A) := by
  have h : RingHom.ker (restrictGerm he.continuousAt) = RingHom.ker Φ.toRingHom := by
    ext a
    rw [RingHom.mem_ker, RingHom.mem_ker, ← map_zero (restrictGerm he.continuousAt),
      ← map_zero Φ.toRingHom]
    change (↑(a.rep ∘ e) : Germ (𝓝 x) ℂ) = ↑((0 : HolOs (e x)).rep ∘ e) ↔ Φ a = Φ 0
    rw [Germ.coe_eq, ← hi.eq_iff, ← HolRing.Hom.comp_apply, ← HolRing.Hom.comp_apply, hw]
    constructor
    · intro ha
      exact HolOs.ext_rep ((HolOs.rep_pull e he a).trans (ha.trans (HolOs.rep_pull e he 0).symm))
    · intro ha
      have hh := HolOs.rep_pull e he a
      rw [ha] at hh
      exact hh.symm.trans (HolOs.rep_pull e he 0)
  exact ⟨(RingHom.quotientKerEquivRange _).symm.trans ((Ideal.quotEquivOfEq h).trans
    (RingHom.quotientKerEquivOfSurjective (f := Φ.toRingHom) hs))⟩

/-- No analytic Nullstellensatz assumption: a nonzero element in the kernel
would divide a nonzero germ from the base of the projection. -/
theorem FiniteProjection.injective_eval (p : FiniteProjection e R x k d) (he : HolAt e x)
    {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A] [IsDomain A]
    (Φ : HolRing.Hom (HolOs (e x)) A) (ev : HolRing.Hom A (HolOs x))
    (hw : ev.comp Φ = HolOs.pull e he)
    (hint : (Φ.comp (HolOs.pull p.base (holAt_iff.mpr p.baseHol))).toRingHom.IsIntegral) :
    Function.Injective ev := by
  let f := (Φ.comp (HolOs.pull p.base (holAt_iff.mpr p.baseHol))).toRingHom
  have inj : Function.Injective (ev.toRingHom.comp f) := by
    have hh : ev.toRingHom.comp f =
        (HolOs.pull (p.base ∘ e) ((holAt_iff.mpr p.baseHol).comp he)).toRingHom := by
      apply RingHom.ext
      intro a
      exact (DFunLike.congr_fun hw _).trans
        (HolOs.pull_comp e he p.base (holAt_iff.mpr p.baseHol) a).symm
    rw [hh]
    exact p.injective_base_pull he
  let := f.toAlgebra
  have : Algebra.IsIntegral (HolOs (p.base (e x))) A := ⟨hint⟩
  let := ev.toRingHom.toAlgebra
  let := (ev.toRingHom.comp f).toAlgebra
  have : IsScalarTower (HolOs (p.base (e x))) A (HolOs x) := IsScalarTower.of_algebraMap_eq' rfl
  exact Algebra.IsAlgebraic.injective_tower_top A (R := HolOs (p.base (e x))) (A := HolOs x) inj

end Projection

section Transfer

variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {m : ℕ}
    {e : π.An (Sp.pt (.id ℂ)) → Cn m} {x : π.An (Sp.pt (.id ℂ))}
    {R : Set (π.An (Sp.pt (.id ℂ)))}

/-- A projection with a presentation on the analytic stalk and finitely many
monic coordinate relations. Neither normality nor faithfulness of evaluation
on the analytic stalk is part of this condition. -/
def PresentedProjection (π : X ⟶ Sp ℂ) {e : π.An (Sp.pt (.id ℂ)) → Cn m}
    {x : π.An (Sp.pt (.id ℂ))} (he : HolAt e x) (R : Set (π.An (Sp.pt (.id ℂ)))) : Prop :=
  ∃ (k d : ℕ) (p : FiniteProjection e R x k d) (Φ : HolRing.Hom (HolOs (e x)) (π.AOs x)),
    Function.Surjective Φ ∧ (π.anHolOs x).comp Φ = HolOs.pull e he ∧
    ∀ i, (Φ.comp (HolOs.pull p.base (holAt_iff.mpr p.baseHol))).toRingHom.IsIntegralElem
      (Φ (HolOs.coord (e x) i))

/-- For an explicit closed embedding, algebraic finiteness of the projection
supplies the coordinate relations on the analytic stalk, not just on its point set. -/
theorem presentedProjection_of_finite {k d : ℕ}
    (t : X ⟶ Caff m) [IsClosedImmersion t] (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
    (q : Caff m ⟶ Caff k) (hq : q ≫ (Caff k ↘ Sp ℂ) = (Caff m ↘ Sp ℂ))
    [IsFinite (t ≫ q)] (p : FiniteProjection ((E₀ m) ∘ t.an ht) R x k d)
    (hw : p.base =ᶠ[𝓝 ((E₀ m) (t.an ht x))] (E₀ k) ∘ q.an hq ∘ (E₀ m).symm) :
    PresentedProjection π ((AffineSpace.regAt_anHomeomorph _).comp (t.regAt_an ht x)) R := by
  obtain ⟨Φ,hs,hΦ,hΓ⟩ := anHolOs_presentation π x t ht
  refine ⟨k,d,p,Φ,hs,hΦ,?_⟩
  let y := (E₀ m) (t.an ht x)
  let g := (π.anOs x).comp (X.germOs ⊤ x.val.support trivial)
  let r := (Φ.comp (HolOs.pull p.base (holAt_iff.mpr p.baseHol))).toRingHom
  have h : r.comp (affGerm (p.base y)) = g.comp (t ≫ q).appTop.hom := by
    apply RingHom.ext
    intro c
    change Φ (HolOs.pull p.base (holAt_iff.mpr p.baseHol) (affGerm (p.base y) c)) = _
    rw [Scheme.Hom.comp_appTop]
    exact (congrArg Φ (affGerm_pull q hq p.base (y := y) (holAt_iff.mpr p.baseHol) hw c)).trans
      (hΓ (q.appTop c))
  intro i
  let c := AffineSpace.coord (Sp ℂ) i
  have hi := (t ≫ q).finite_appTop.to_isIntegral (t.appTop c)
  obtain ⟨P,hP,hz⟩ := hi.map g
  change r.IsIntegralElem (Φ (HolOs.coord y i))
  refine ⟨P.map (affGerm (p.base y)), hP.map _, ?_⟩
  rw [Polynomial.eval₂_map, h, ← affGerm_coord, hΓ]
  exact hz

/-- A bridge from the algebraic completion all the way to the image ring in
`NormalProjectionAt`. In particular this is not a comparison just at smooth points. -/
theorem normalProjectionAt_of_algebraicCompletion [LocallyOfFiniteType π]
    (hc : Continuous e) (he : HolAt e x)
    (hn : IsDomain (localCompletion (X.Os x.val.support)) ∧
      IsIntegrallyClosed (localCompletion (X.Os x.val.support)))
    (hp : PresentedProjection π he R) : NormalProjectionAt hc R x := by
  obtain ⟨k,d,p,Φ,hs,hw,hi⟩ := hp
  obtain ⟨_, _⟩ := normal_AOs_of_algebraicCompletion π x hn
  have h := p.injective_eval he Φ (π.anHolOs x) hw
    (integral_of_coordinates (holAt_iff.mpr p.baseHol) Φ hs hi)
  obtain ⟨a⟩ := ambientRing_equiv_of_presentation he Φ (π.anHolOs x) hs hw h
  have hd : IsDomain (ambientRing he.continuousAt) := a.injective.isDomain _
  exact ⟨hd, IsIntegrallyClosed.of_equiv a.symm, k, d, ⟨p⟩⟩

/-- Purely geometric data: off the cut the given sheets come from a projection
finite on `X`. Compatibility is only required as a germ in the ambient space. -/
def AlgebraicProjectionAt (t : X ⟶ Caff m) (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
    (R : Set (π.An s₀)) (x : π.An s₀) : Prop :=
  ∃ (k d : ℕ) (q : Caff m ⟶ Caff k) (hq : q ≫ (Caff k ↘ Sp ℂ) = (Caff m ↘ Sp ℂ)),
    IsFinite (t ≫ q) ∧ ∃ p : FiniteProjection ((E₀ m) ∘ t.an ht) R x k d,
      p.base =ᶠ[𝓝 ((E₀ m) (t.an ht x))] (E₀ k) ∘ q.an hq ∘ (E₀ m).symm

/-- Scalar extension in specified algebraic coordinates. Neither a presentation of
the analytic stalk nor faithfulness of its evaluation has to be supplied. -/
theorem scalarRemovable_of_algebraicCompletion [LocallyOfFiniteType π]
    (t : X ⟶ Caff m) [IsClosedImmersion t] (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
    (R : Set (π.An s₀))
    (hn : ∀ x ∉ R, let A := localCompletion (X.Os x.val.support)
                   IsDomain A ∧ IsIntegrallyClosed A)
    (hp : ∀ x ∉ R, AlgebraicProjectionAt t ht R x) :
    ScalarRemovable ((E₀ m) ∘ t.an ht) R := by
  apply scalarRemovable_normal ((E₀ m).continuous.comp (t.continuous_an ht))
  intro x hx
  obtain ⟨k,d,q,hq,_,p,hw⟩ := hp x hx
  exact normalProjectionAt_of_algebraicCompletion _ _ (hn x hx)
    (presentedProjection_of_finite t ht q hq p hw)

end Transfer

end Q478.Res.Glue

namespace Positive.TheoremSix.Isolated
open Q478.Res.Glue

variable {B R : Atlas (Sp ℂ)} {J : ComplexAtlas R}

/-- The same coordinates as `NormalTest`, and only points off the smooth locus. -/
theorem normalTest_of_completion (I : ComplexAtlas B) [IsAffine B.U]
    (hn : let E := (coordinates I).choose_spec
          ∀ x ∉ regular I,
            let A := ambientCompletion (E.choose_spec.embed.continuous.continuousAt (x := x))
            IsDomain A ∧ IsIntegrallyClosed A)
    (hp : ∀ x ∉ regular I, ∃ k d,
      Nonempty (FiniteProjection (coordinates I).choose_spec.choose (regular I) x k d)) :
    NormalTest I := by
  intro x hx
  exact normalProjectionAt_of_completion _ _ x (hn x hx) (hp x hx)

/-- The algebraic-completion version of the original singular-point test. -/
theorem normalTest_of_algebraicCompletion (I : ComplexAtlas B) [IsAffine B.U]
    (hn : ∀ x ∉ regular I, let A := localCompletion (I.obj.X.Os x.val.support)
                          IsDomain A ∧ IsIntegrallyClosed A)
    (hp : ∀ x ∉ regular I, PresentedProjection I.obj.π
      ((coordinates I).choose_spec.choose_spec.hol x) (regular I)) : NormalTest I := by
  have : IsSFT I.obj.π := I.objFT
  intro x hx
  exact normalProjectionAt_of_algebraicCompletion _ _ (hn x hx) (hp x hx)

attribute [local instance] ImmersedPatch.affine

/-- Interface for `ContinuationReduction.isolated`, keeping both original guards. -/
theorem test_of_completion (P : ImmersedPatch J)
    (hn : (bad (I := P.J) J P.f).Nonempty → ¬ Smooth P.J.obj.π →
      let E := (coordinates P.J).choose_spec
      ∀ x ∉ regular P.J,
        let A := ambientCompletion (E.choose_spec.embed.continuous.continuousAt (x := x))
        IsDomain A ∧ IsIntegrallyClosed A)
    (hp : (bad (I := P.J) J P.f).Nonempty → ¬ Smooth P.J.obj.π →
      ∀ x ∉ regular P.J, ∃ k d,
        Nonempty (FiniteProjection (coordinates P.J).choose_spec.choose (regular P.J) x k d)) :
    Test P := fun hb hs ↦ normalTest_of_completion P.J (hn hb hs) (hp hb hs)

/-- Algebraic route to the patch input of `ContinuationReduction.isolated`.
The hypotheses are requested only when `Test` itself is active. -/
theorem test_of_algebraicCompletion (P : ImmersedPatch J)
    (hn : (bad (I := P.J) J P.f).Nonempty → ¬ Smooth P.J.obj.π →
      ∀ x ∉ regular P.J, let A := localCompletion (P.J.obj.X.Os x.val.support)
                        IsDomain A ∧ IsIntegrallyClosed A)
    (hp : (bad (I := P.J) J P.f).Nonempty → ¬ Smooth P.J.obj.π →
      ∀ x ∉ regular P.J, PresentedProjection P.J.obj.π
        ((coordinates P.J).choose_spec.choose_spec.hol x) (regular P.J)) :
    Test P := fun hb hs ↦ normalTest_of_algebraicCompletion P.J (hn hb hs) (hp hb hs)

section ExplicitEmbedding

open Q478.Res Positive.ResolutionGerms Positive.ResolutionFinite Positive.ResolutionArrows
open Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct

/-- `coordinates` exposes only `Ambient`, not a particular algebraic immersion.
Use an explicit immersion here instead, retaining it through the passage from the
smooth locus to the comparison open. -/
theorem Part.remove_finite_of_algebraicCompletion {I : ComplexAtlas B}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p} (A : Part I J f hp)
    {m : ℕ} (t : I.obj.X ⟶ 𝔸(Fin m; Sp ℂ)) [IsClosedImmersion t]
    (ht : t ≫ (𝔸(Fin m; Sp ℂ) ↘ Sp ℂ) = I.obj.π)
    (hn : ∀ x ∉ regular I, let C := localCompletion (I.obj.X.Os x.val.support)
                          IsDomain C ∧ IsIntegrallyClosed C)
    (hs : ∀ x ∉ regular I, AlgebraicProjectionAt t ht (regular I) x)
    (fin : (bad (I := I) J f).Finite) :
    let e := AffineSpace.anHomeomorph (Fin m) (Sp.pt (.id ℂ)) ∘ t.an ht
    let U := locus A.U.ι I.obj.π (Sp.pt (.id ℂ))
    Ambient e U ∧ ScalarRemovable e U := by
  have : IsSFT I.obj.π := I.objFT
  have sm : Smooth (I.obj.π.smoothLocus.ι ≫ I.obj.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  exact A.remove_finite (affine_ambient sm t ht)
    (scalarRemovable_of_algebraicCompletion t ht (regular I) hn hs) fin

attribute [local instance] ImmersedPatch.finite

/-- The singular branch of `Comparison.germs_of_continuation`, without assuming
`Test P` or any relation between `t` and the opaque choice in `coordinates`. -/
theorem Comparison.at_bad_of_algebraicCompletion
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {period : J.obj.ratPt → Set (D.Domain b)}
    {hr : L.Resolves i J.reduced.obj.π r} (C : Comparison J hr) [Countable Γ]
    (hi : DenseRange i) (hc : ContinuesOff hr hΓ period)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (P : ImmersedPatch J) {m : ℕ} (t : P.J.obj.X ⟶ 𝔸(Fin m; Sp ℂ)) [IsClosedImmersion t]
    (ht : t ≫ (𝔸(Fin m; Sp ℂ) ↘ Sp ℂ) = P.J.obj.π)
    (hn : ∀ x ∉ regular P.J, let A := localCompletion (P.J.obj.X.Os x.val.support)
                            IsDomain A ∧ IsIntegrallyClosed A)
    (hs : ∀ x ∉ regular P.J, AlgebraicProjectionAt t ht (regular P.J) x)
    (x : P.J.obj.ratPt) (hx : x ∈ bad (I := P.J) J P.f) :
    letI := D.flagAction b Γ hΓ
    AtFlag (I := P.J) Γ (fun y ↦ Subtype.val '' period (P.f.pt y)) x := by
  obtain ⟨A⟩ := part_exists P.conn P.normal P.pos P.f C.hp dim
  obtain ⟨he,hrm⟩ := A.remove_finite_of_algebraicCompletion t ht hn hs
    (bad_finite (I := P.J) P.f dim)
  exact C.at_bad_of_continuation hi hc A he hrm x hx

end ExplicitEmbedding

end Positive.TheoremSix.Isolated

#print axioms Q478.Res.Glue.normal_of_faithfullyFlat
#print axioms Q478.Res.Glue.normal_of_completion
#print axioms Q478.Res.Glue.anOs_completionEquiv
#print axioms Q478.Res.Glue.normal_AOs_of_algebraicCompletion
#print axioms Q478.Res.Glue.anHolOs_presentation
#print axioms Q478.Res.Glue.integral_of_coordinates
#print axioms Q478.Res.Glue.FiniteProjection.injective_eval
#print axioms Q478.Res.Glue.ambientRing_equiv_of_presentation
#print axioms Q478.Res.Glue.normal_ambientRing_of_completion
#print axioms Q478.Res.Glue.normalProjectionAt_of_completion
#print axioms Positive.TheoremSix.Isolated.normalTest_of_completion
#print axioms Positive.TheoremSix.Isolated.test_of_completion
#print axioms Q478.Res.Glue.normalProjectionAt_of_algebraicCompletion
#print axioms Positive.TheoremSix.Isolated.normalTest_of_algebraicCompletion
#print axioms Q478.Res.Glue.presentedProjection_of_finite
#print axioms Positive.TheoremSix.Isolated.test_of_algebraicCompletion
#print axioms Q478.Res.Glue.scalarRemovable_of_algebraicCompletion
#print axioms Positive.TheoremSix.Isolated.Part.remove_finite_of_algebraicCompletion
#print axioms Positive.TheoremSix.Isolated.Comparison.at_bad_of_algebraicCompletion
