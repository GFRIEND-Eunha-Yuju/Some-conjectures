import HiggsUniform

/-! # Pullback minors and determinant sections for the Higgs estimate (§4)

The datum on a model is a bundle map, tested at just one stalk. Its top
wedge produces sections in all positive degrees. Extra scalar rows can
be tested simultaneously with the contraction, without a kernel hypothesis.
-/
open Module
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Filter
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection
namespace Higgs
variable {Y Z : Scheme.{0}} [IsIntegral Z] {M V : ModSh.{0,0,0} Z.𝒪}

/-- Realize the effective difference as a nonzero morphism of the given lines. -/
theorem hom_of_eff {A B : Z.Line} (he : Eff (B / A)) :
    ∃ f : A.toMod.Hom B.toMod, f ≠ 0 := by
  obtain ⟨s,hs,hne⟩ := eff_iff_atGen.mp he
  rw [div_eq_mul_inv, mul_comm] at hs
  let f : A.toMod.Hom B.toMod := ModSh.homOfLine s (fun x _ => hs x)
  refine ⟨f, fun hf => hne ?_⟩
  have hz : f (genericPoint Z) (1 : Z.Fn) = 0 := by rw [hf]; rfl
  change (1 : Z.Fn) • Z.atGen s = 0 at hz
  rwa [one_smul] at hz

/-- A single effective power gives an unbounded sequence, even with
unequal exponents. No choice of a common denominator across models. -/
theorem Grading.TwistedSections.of_qEff {C : Grading M V} {K : Z.Line} {a b l : ℕ}
    (h : QEff (C.source.detLine ^ a / K ^ b)) (ha : 0 < a) (hb : 0 < b)
    (hl : a ≤ l * b) : C.TwistedSections K l := by
  obtain ⟨m,hm,he⟩ := h
  refine ⟨1,0,fun r => ?_⟩
  let t := m * (r+1)
  have ht : 0 < t := Nat.mul_pos hm (Nat.succ_pos _)
  refine ⟨a*t,b*t,Nat.mul_pos ha ht,?_,?_,hom_of_eff ?_⟩
  · exact (Nat.le_succ r).trans ((Nat.le_mul_of_pos_left _ hm).trans
      (Nat.le_mul_of_pos_left _ hb))
  · rw [Nat.add_zero, ← Nat.mul_assoc l b t]
    exact Nat.mul_le_mul_right _ hl
  · rw [one_mul, pow_mul _ a t, pow_mul K b t, ← div_pow]
    simpa only [t, pow_mul] using he.pow (r+1)

/-- The determinant comparison retains the actual line on the base. -/
theorem Grading.eff_det_pullback (C : Grading M V) (μ : Z ⟶ Y)
    {U : ModSh.{0,0,0} Y.𝒪} (hu : U.VBOfRank C.rank)
    (φ : (μ.map𝒪.pullMod U).Hom C.source) {x : Z} (hi : Function.Injective (φ x)) :
    Eff (C.source.detLine / μ.lineMap U.detLine) := by
  have he := eff_det φ (hu.pull μ) C.vb (x := x) hi
  rw [div_eq_mul_inv] at he ⊢
  exact ((LineBundle.Isomorphic.refl _).mul (hu.detLine_pull μ).inv).eff_iff.mp he

theorem Grading.sections_of_pullback (C : Grading M V) (μ : Z ⟶ Y)
    {U : ModSh.{0,0,0} Y.𝒪} (hu : U.VBOfRank C.rank)
    (φ : (μ.map𝒪.pullMod U).Hom C.source) {x : Z} (hi : Function.Injective (φ x)) :
    C.TwistedSections (μ.lineMap U.detLine) 1 := by
  apply Grading.TwistedSections.of_qEff (a := 1) (b := 1) _ Nat.one_pos Nat.one_pos le_rfl
  simpa only [pow_one] using (C.eff_det_pullback μ hu φ hi).qEff

theorem Grading.weight_of_pullback (C : Grading M V) (μ : Z ⟶ Y)
    {U : ModSh.{0,0,0} Y.𝒪} (hu : U.VBOfRank C.rank)
    (φ : (μ.map𝒪.pullMod U).Hom C.source) {x : Z} (hi : Function.Injective (φ x)) :
    Approximable (C.weight ^ 1 / μ.lineMap U.detLine) := by
  have he := C.eff_det_pullback μ hu φ hi
  rw [pow_one, div_eq_mul_inv]
  rw [div_eq_mul_inv] at he
  exact approximable_of_qEff ((C.detLine.mul (.refl _)).qEff_iff.mp he.qEff)

private theorem trivial_rows (Z : Scheme.{0}) [IsIntegral Z] (r : ℕ) :
    let B := ModSh.pi (fun _ : Fin r => (1 : Z.Line).toMod)
    B.VBOfRank r ∧ Approximable B.detLine⁻¹ := by
  let B := ModSh.pi (fun _ : Fin r => (1 : Z.Line).toMod)
  have hb : B.VBOfRank r := by
    have h1 : (1 : Z.Line).toMod.VBOfRank 1 :=
      ModSh.vbOfRank_of_freeAt (fun y => (1 : Z.Line).freeAt y) (by simp)
    have h' : B.VBOfRank (∑ _i : Fin r, 1) := ModSh.VBOfRank.pi (fun _ => h1)
    simpa using h'
  have e : B.detLine.Isomorphic (∏ _i : Fin r, (1 : Z.Line)) := by
    apply LineBundle.isomorphic_iff_equiv.mpr
    exact ⟨hb.detEquiv.symm.trans (ModSh.detPiLine (fun _ : Fin r => (1 : Z.Line))
      (Equiv.refl (Fin r)))⟩
  refine ⟨hb,approximable_of_isomorphic e.inv.symm ?_⟩
  simpa using (approximable_of_qEff (X := Z) qEff_one)

/-- One injective composite gives both the determinant comparison and the
augmented minor used in the original geometric test. -/
theorem ModelTest.of_pullback_minor {π : Z ⟶ Sp ℂ} {D : Set Z}
    (C : Grading (logCotangent π D) V) (μ : Z ⟶ Y)
    {U : ModSh.{0,0,0} Y.𝒪} {n r : ℕ} (hu : U.VBOfRank (n+r)) (hr : C.rank = n+r)
    (φ : (μ.map𝒪.pullMod U).Hom C.source) (g : Fin r → C.source.Hom (1 : Z.Line).toMod)
    {x : Z} (hi : Function.Injective (((C.contraction.prod (ModSh.Hom.pi g)).comp φ) x)) :
    ModelTest π D (μ.lineMap U.detLine) 1 n := by
  let B := ModSh.pi (fun _ : Fin r => (1 : Z.Line).toMod)
  let w : C.source.Hom B := ModSh.Hom.pi g
  have hinj : Function.Injective (φ x) := fun _ _ he => hi (congrArg (C.contraction.prod w x) he)
  obtain ⟨v⟩ := (hu.pull μ).exists_os_basis x
  obtain ⟨hb,hd⟩ := trivial_rows Z r
  refine ⟨V,C,C.weight_of_pullback μ (hr.symm ▸ hu) φ hinj,
    Or.inl ⟨r,B,w,hb,hr,hd,x,φ x ∘ v,?_⟩⟩
  exact v.linearIndependent.map' (((C.contraction.prod w).comp φ) x) (LinearMap.ker_eq_bot.mpr hi)

local notation "η" => genericPoint Z

/-- Generic injectivity of the augmented map forces the restricted scalar
rows to span the dual of the actual kernel, even for a singular kernel. -/
theorem DualGenerated.of_extra_rows {p r : ℕ} (u : V.Hom M) (hv : V.VBOfRank p)
    (g : Fin r → V.Hom (1 : Z.Line).toMod)
    (hi : Function.Injective ((u.prod (ModSh.Hom.pi g)) η)) : DualGenerated u.ker.mod := by
  let : Field (Z.𝒪 η) := inferInstanceAs (Field Z.Fn)
  let := (hv.vb η).finite
  have : Module.Finite (Z.𝒪 η) (u.ker.mod η) :=
    inferInstanceAs (Module.Finite (Z.𝒪 η) (LinearMap.ker (u η)))
  let W := Submodule.span (Z.𝒪 η) (Set.range fun f : u.ker.mod.Hom Z.𝒪.self =>
    (f η : Dual (Z.𝒪 η) (u.ker.mod η)))
  have hz : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    change z = 0
    apply Subtype.ext
    apply hi
    refine Prod.ext (z.property.trans (map_zero (u η)).symm) ?_
    funext i
    have he := (Submodule.mem_dualCoannihilator z).mp hz
      ((g i).comp u.ker.subtype η) (Submodule.subset_span ⟨(g i).comp u.ker.subtype,rfl⟩)
    exact he.trans (map_zero (g i η)).symm
  change W = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hz]
  exact Submodule.dualAnnihilator_bot

/-- For internal arrows ask only that the pairing has no left radical.
The right radical already vanishes by `Arrow.sep`. Positive dual ranks
and a nonzero last source exclude uncounted isolated pieces. -/
def Grading.Reduced {V : ModSh.{0,0,0} Z.𝒪} : Grading M V → Prop
  | .last a => 0 < a.p ∧ 0 < a.q
  | .cons a t => 0 < a.q ∧ Function.Injective (a.ev η) ∧ t.Reduced

theorem Grading.first_le (C : Grading M V) :
    ∃ p, V.VBOfRank p ∧ p ≤ C.parityRanks.1 := by
  cases C with
  | last a => exact ⟨_,a.hE,le_rfl⟩
  | cons a t => exact ⟨_,a.hE,Nat.le_add_right _ _⟩

theorem Grading.Reduced.bounds {C : Grading M V} (h : C.Reduced) :
    C.boundedDuals ∧ C.parityRanks.1 + C.parityRanks.2 ≤ 2 * C.rank := by
  let : Field (Z.𝒪 η) := inferInstanceAs (Field Z.Fn)
  induction C with
  | last a =>
    change 0 < a.p ∧ 0 < a.q at h
    refine ⟨trivial,?_⟩
    change a.p + a.q ≤ 2 * (a.q * a.p)
    rw [two_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ h.2) (Nat.le_mul_of_pos_right _ h.1)
  | @cons E F a t ih =>
    change 0 < a.q ∧ Function.Injective (a.ev η) ∧ t.Reduced at h
    obtain ⟨ht,hs⟩ := ih h.2.2
    obtain ⟨p,hp,hle⟩ := t.first_le
    let := (hp.vb η).finite
    have he : a.q ≤ p := by
      let ev : a.G η →ₗ[Z.𝒪 η] Dual (Z.𝒪 η) (F η) := a.ev η
      have hle' := LinearMap.finrank_le_finrank_of_injective (f := ev) h.2.1
      rwa [Subspace.dual_finrank_eq,hp.finrank η,a.hG.finrank η] at hle'
    refine ⟨⟨he.trans hle,ht⟩,?_⟩
    change a.p + t.parityRanks.2 + t.parityRanks.1 ≤ 2 * (a.q * a.p + t.rank)
    have := Nat.le_mul_of_pos_left a.p h.1
    omega

/-- Determine the rank from the two injections. -/
theorem Grading.rank_of_injections (C : Grading M V) (μ : Z ⟶ Y)
    {U : ModSh.{0,0,0} Y.𝒪} {n r : ℕ} (hu : U.VBOfRank (n+r)) (hm : M.VBOfRank n)
    (φ : (μ.map𝒪.pullMod U).Hom C.source) (g : Fin r → C.source.Hom (1 : Z.Line).toMod)
    (hi : Function.Injective (φ η)) (hw : Function.Injective ((C.contraction.prod (ModSh.Hom.pi g)) η)) :
    C.rank = n + r := by
  let : Field (Z.𝒪 η) := inferInstanceAs (Field Z.Fn)
  have ht := hm.prod (trivial_rows Z r).1
  let := (C.vb.vb η).finite
  let := (ht.vb η).finite
  have h₁ := LinearMap.finrank_le_finrank_of_injective hi
  have h₂ := LinearMap.finrank_le_finrank_of_injective hw
  rw [C.vb.finrank η, (hu.pull μ).finrank η] at h₁
  rw [C.vb.finrank η, ht.finrank η] at h₂
  exact Nat.le_antisymm h₂ h₁

open scoped TensorProduct

private theorem kills_tensor {E F : ModSh.{0,0,0} Z.𝒪} {x : Z} {k : Type} [Field k]
    [Algebra (Z.Os x) k] (a : Arrow M E F) (δ : M x →ₗ[Z.Os x] k)
    (h : ∀ g e, δ (ks a.θ a.ev x (g ⊗ₜ[Z.Os x] e)) = 0) (z : (a.G.tensor E) x) :
    δ (ks a.θ a.ev x z) = 0 := by
  change a.G x ⊗[Z.Os x] E x at z
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, zero_add]
  | tmul g e => exact h g e

private theorem kills_contract (C : Grading M V) {x : Z} {k : Type} [Field k]
    [Algebra (Z.Os x) k] (δ : M x →ₗ[Z.Os x] k) (h : C.kills δ) (z : C.source x) :
    δ (C.contraction x z) = 0 := by
  induction C with
  | last a => exact kills_tensor a δ h z
  | cons a t ih =>
    change (∀ g e, δ (ks a.θ a.ev x (g ⊗ₜ[Z.Os x] e)) = 0) ∧ t.kills δ at h
    change δ (ks a.θ a.ev x z.1 + t.contraction x z.2) = 0
    rw [map_add, kills_tensor a δ h.1, ih h.2, zero_add]

/-- A stalk surjection proves the original tangent test at a complex point. -/
theorem Grading.detects_of_stalk (C : Grading M V) (x : Z.pt ℂ)
    (hs : Function.Surjective (C.contraction x.support)) : C.DetectsAt x := by
  let := x.evalOs.toAlgebra
  intro δ h
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := hs y
  exact kills_contract C δ h z
end Higgs

variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} {O : SchFT ℂ}
  {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
  {B : Window J.source J.target X O.ratPt} {hf : IsCoveringMap f} {h : J.Laws f L}

/-- Produce the original `RankSections` for strings with nondegenerate internal
pairings. The two generic matrix tests fix the rank, supply the determinant
maps and generate the kernel dual. There is no kernel bundle assumption. -/
theorem RankSections.of_pullback_minors
    (data : ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
      (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
    ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
      (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
    ∃ (F : Type) (_ : Finite F) (U : F → ModSh.{0,0,0} Y.X.𝒪) (r : F → ℕ),
      Higgs.OnModels j (AtlasArc B hf h j) fun Z _ μ D =>
        ∃ (i : F) (V : ModSh.{0,0,0} Z.X.𝒪)
          (C : Higgs.Grading (logCotangent (μ.hom ≫ Y.π) D) V),
          Big (U i).detLine ∧ (U i).VBOfRank (dim Y.X + r i) ∧ C.Reduced ∧
          (∃ φ : (μ.hom.map𝒪.pullMod (U i)).Hom C.source,
            Function.Injective (φ (genericPoint Z.X))) ∧
          (∃ g : Fin (r i) → C.source.Hom (1 : Z.X.Line).toMod,
            Function.Injective (C.contraction.prod (ModSh.Hom.pi g) (genericPoint Z.X))) ∧
          (∃ x : Z.X.pt ℂ, Function.Surjective (C.contraction x.support))) :
    RankSections B hf h := by
  intro Y hsm hp hi j hj hd ι hι I hs he
  obtain ⟨F,hF,U,r,q⟩ := data Y j hd ι I hs he
  obtain ⟨d,hd'⟩ := (eventually_all.mpr (fun i => eventually_ge_atTop (r i))).exists
  refine ⟨F,hF,fun i => (U i).detLine,fun _ _ => 1,2 * (dim Y.X + d),?_⟩
  intro A hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb hdom hdim P
  obtain ⟨i,V,C,hbig,hu,hred,⟨φ,hφ⟩,⟨g,hg⟩,⟨x,hx⟩⟩ := q A ρ Z w μ hr hc pb hdim P
  have hm := (Higgs.sncn_of_dim P.crossings).logCot
  rw [hdim] at hm
  have heq := C.rank_of_injections μ.hom hu hm φ g hφ hg
  obtain ⟨hb,hN⟩ := hred.bounds
  refine ⟨i,V,C,hbig,hb,hN.trans ?_,C.sections_of_pullback μ.hom (heq.symm ▸ hu) φ hφ,
    ⟨x,C.detects_of_stalk x hx⟩,Or.inr (Or.inr (Or.inl
      (Higgs.DualGenerated.of_extra_rows C.contraction C.vb g hg)))⟩
  rw [heq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (hd' i) _)

end Positive.Active
#print axioms Positive.Active.Higgs.ModelTest.of_pullback_minor
#print axioms Positive.Active.RankSections.of_pullback_minors
end
