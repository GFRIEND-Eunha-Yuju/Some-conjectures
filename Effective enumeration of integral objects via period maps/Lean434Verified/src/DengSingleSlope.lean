import DengArcSheet

/-! # One slope and one contraction image on the actual terminal sheet

For the cleared big line `H` and any proposed auxiliary line `L`, choose
`n` with `H^n / L` effective, then set `s = n+1`. This leaves the big
factor `H` in `H^s / L`. Only one degree `s*b` with twist `L^b` is needed.
The weaker test below restricts the global sections of the reflexive power
to the image of the *actual* cleared tensor, not the entire kernel.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary KernelSym
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {H L A : X.Line} {s b d : ℕ}
  {K M : ModSh.{0,0,0} X.𝒪}
local notation "η" => genericPoint X

/-- An explicit effective exponent is sufficient; it need not be minimal. -/
theorem big_succ_div (hH : Big H) {n : ℕ} (he : Eff (H^n / L)) :
    Big (H^(n+1) / L) := by
  rw [pow_succ', mul_div_assoc]
  exact hH.mul_qEff he.qEff

section Slope
variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- Fix the slope before any kernel, tensor, vector, or denominator is chosen. -/
def singleSlope (hH : Big H) (L : X.Line) : ℕ := by
  classical
  exact Nat.find (hH.exists_eff_div L) + 1

theorem singleSlope_spec (hH : Big H) (L : X.Line) :
    0 < singleSlope hH L ∧ Eff (H^(singleSlope hH L - 1) / L) ∧
      Big (H^singleSlope hH L / L) := by
  classical
  have he := (Nat.find_spec (hH.exists_eff_div L)).2
  exact ⟨Nat.succ_pos _, he, big_succ_div hH he⟩
end Slope

/-- The actual contraction image over the function field. The line twist does
not change the underlying stalk. No projection onto a global line is used. -/
def contractionImage (hM : M.VB) (u : H.toMod.Hom (K.tensor M)) :
    Submodule (X.𝒪 η) (K η) :=
  LinearMap.range (show cotDual hM η →ₗ[X.𝒪 η] K η from contractCoeff hM u η)

theorem contractionImage_finite (hK : K.FP) (hM : M.VB) (u : H.toMod.Hom (K.tensor M)) :
    Module.Finite (X.𝒪 η) (contractionImage hM u) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  have := (hK.ft η).finite
  exact Module.Finite.of_injective (contractionImage hM u).subtype (Submodule.subtype_injective _)

/-- The image of global evaluation after taking the function-field span. -/
def sectionImage (N : ModSh.{0,0,0} X.𝒪) : Submodule (X.𝒪 η) (N η) :=
  Submodule.span (X.𝒪 η) (Set.range fun a : N.Sections => a η ())

theorem sectionImage_finite {N : ModSh.{0,0,0} X.𝒪} (hN : N.FP) :
    Module.Finite (X.𝒪 η) (sectionImage N) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  have := (hN.ft η).finite
  exact Module.Finite.of_injective (sectionImage N).subtype (Submodule.subtype_injective _)

variable [IsLocallyNoetherian X]

/-- Evaluate the reflexive hull directly; a global section need not lift to
an unreflexivized symmetric power. -/
def powerPairing (hK : K.FP) (A : X.Line) (d : ℕ) :
    ((dualPower hK d).twist A).Pairing (symSheaf K d) A.toMod :=
  twistPairing (hullPairing (symSheaf_fp (dual_fp hK) d) (dual_fp _)
    (pairing (hK.eval X.𝒪.self) d)) A

/-- The global evaluation image is not annihilated on one tuple in `W`.
The slots may be different. This is weaker than spanning the generic stalk. -/
def SeesImage (hK : K.FP) (A : X.Line) (d : ℕ) (W : Submodule (X.𝒪 η) (K η)) : Prop :=
  ∃ v : Fin d → W, ¬ sectionImage ((dualPower hK d).twist A) ≤
    LinearMap.ker ((powerPairing hK A d).flip η (quotient K d η (fun j => (v j).val)))

/-- Non-annihilation is witnessed by an actual global section, not merely
by a vector in a generic symmetric power. -/
theorem seesImage_iff {hK : K.FP} {W : Submodule (X.𝒪 η) (K η)} :
    SeesImage hK A d W ↔ ∃ a : ((dualPower hK d).twist A).Sections, ∃ v : Fin d → W,
      powerPairing hK A d η (a η ()) (quotient K d η (fun j => (v j).val)) ≠ 0 := by
  constructor
  · rintro ⟨v, hv⟩
    by_contra! h
    apply hv
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact h a v
  · rintro ⟨a, v, ha⟩
    exact ⟨v, fun h => ha (h (Submodule.subset_span ⟨a, rfl⟩))⟩

/-- One generic generation test suffices for any nonzero contraction image.
Only this implication uses characteristic zero (the matching factorial). -/
theorem seesImage_of_generated [CharZero X.Fn] {hK : K.FP}
    {W : Submodule (X.𝒪 η) (K η)} {v : K η} (hv : v ∈ W) (hne : v ≠ 0)
    (hg : GeneratedAtGeneric ((dualPower hK d).twist A)) : SeesImage hK A d W := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (X.𝒪 η) hne
  let z : Sym[X.𝒪 η]^d ((hK.ihom X.𝒪.self) η) := SymmetricPower.tprod (X.𝒪 η) (fun _ => f)
  let hp := symSheaf_fp (dual_fp hK) d
  refine ⟨fun _ => ⟨v, hv⟩, fun h => ?_⟩
  have hz := h (hg.ge (Submodule.mem_top (R := X.𝒪 η) (M := (dualPower hK d).twist A η)
    (x := intoHull hp (dual_fp hp) η z)))
  change matchPair d (hK.eval X.𝒪.self η) z (SymmetricPower.tprod (X.𝒪 η) (fun _ => v)) = 0 at hz
  unfold z at hz
  rw [matchPair_diag] at hz
  have hn : (d.factorial : X.𝒪 η) ≠ 0 :=
    (show (d.factorial : X.Fn) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact mul_ne_zero hn (pow_ne_zero d hf) hz

/-- A single nonzero slice of the actual tensor is enough for generation. -/
theorem contraction_sees_of_generated [CharZero X.Fn] {hK : K.FP} (hM : M.VB)
    (u : H.toMod.Hom (K.tensor M)) {a : H.toMod η} (ha : u η a ≠ 0)
    (hg : GeneratedAtGeneric ((dualPower hK d).twist A)) :
    SeesImage hK A d (contractionImage hM u) := by
  have hn : ModSh.lineCoeff u η ≠ 0 := by
    intro hz
    apply ha
    rw [← ModSh.lineCoeff_apply, hz, smul_zero]
  obtain ⟨f, hf⟩ := contractRight_detects (K := K) hM hn
  exact seesImage_of_generated (v := contractCoeff hM u η f) ⟨f, rfl⟩ hf hg

/-- Feed the independent covectors back into the cleared tensor. No positivity
is used here: the source line is exactly `(H^s / L)^b`. -/
theorem tensor_of_single_image {hK : K.FP} (hM : M.VB) (u : H.toMod.Hom (K.tensor M))
    (ht : SeesImage hK (L^b) (s*b) (contractionImage hM u)) :
    ∃ g : ((H^s / L)^b).toMod.Hom (power M (s*b)), g η (1 : X.𝒪 η) ≠ 0 := by
  obtain ⟨a, v, ha⟩ := seesImage_iff.mp ht
  have hv (j : Fin (s*b)) : ∃ f : cotDual hM η, contractCoeff hM u η f = (v j).val :=
    (v j).property
  choose f hf using hv
  let φ := (quotient K (s*b)).postcomp ((powerPairing hK (L^b) (s*b)).applySections a)
  have hn : twistInputs φ (contractCoeff hM u) η f ≠ 0 := by
    change φ η (fun j => contractCoeff hM u η (f j)) ≠ 0
    rw [funext hf]
    exact ha
  have he : H⁻¹ ^ (s*b) * L^b = ((H^s / L)^b)⁻¹ := by
    rw [inv_pow, pow_mul, div_pow, inv_div, div_eq_mul_inv, mul_comm]
  have hp : ∃ ψ : ModSh.Multi (fun _ : Fin (s*b) => cotDual hM) (((H^s / L)^b)⁻¹).toMod,
      ψ η f ≠ 0 := by
    rw [← he]
    exact ⟨twistInputs φ (contractCoeff hM u), hn⟩
  obtain ⟨ψ, hψ⟩ := hp
  exact tensor_line_of_dual hM η ψ f hψ

/-- Flatten the ordinary tensor and apply the arc theorem, including order zero. -/
theorem big_of_single_image_arc {π : X ⟶ Sp ℂ} [IsProjective π] [Smooth π] {k : ℕ}
    {hK : K.FP} (hM : (power (cotangent π) k).VB)
    (u : H.toMod.Hom (K.tensor (power (cotangent π) k)))
    (hbig : Big (H^s / L)) (hb : 0 < b)
    (ht : SeesImage hK (L^b) (s*b) (contractionImage hM u)) : Big (canonical π) := by
  obtain ⟨g, hg⟩ := tensor_of_single_image hM u ht
  let e := powerBlocks (cotangent π) k (s*b)
  exact big_of_ordinary_tensor_arc (hbig.pow hb) (e.toHom.comp g) ((e η).map_ne_zero_iff.mpr hg)

/-- The unique last order is fixed by the grading and initial map. -/
def Chain.lastOrder (C : Chain M K) (i : H.toMod.Hom K) (hi : i ≠ 0) : ℕ :=
  (C.exists_max i hi).choose

omit [IsIntegral X] [IsLocallyNoetherian X] in
theorem Chain.lastOrder_last (C : Chain M K) (i : H.toMod.Hom K) (hi : i ≠ 0) :
    C.Last i (C.lastOrder i hi) := (C.exists_max i hi).choose_spec

#print axioms singleSlope_spec
#print axioms contractionImage_finite
#print axioms sectionImage_finite
#print axioms seesImage_iff
#print axioms contraction_sees_of_generated
#print axioms tensor_of_single_image
#print axioms big_of_single_image_arc
#print axioms Chain.lastOrder_last
end Positive.Active.Deng
open Set Filter Topology CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.SelectedFrame.Restriction
open Deng Deng.KernelSym Higgs OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {Λ : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H Λ f P} {r : F.Restriction} {W : WindowCompletion P.O}
    {D : W.T.X.Line} {l : ℕ}

variable (T : r.Twisted W D l)

/-- The only slope requested on this sheet. In particular `C`, `i` and `b`
are not arguments, and the auxiliary line need not be ample. -/
def Twisted.kernelSlope (L : T.B.Z.X.Line) : ℕ := by
  have := T.B.proj
  have := IsProjective.isProper T.B.Z.π
  have := QuasiCompact.compactSpace_of_compactSpace T.B.Z.π
  have := quasiSeparatedSpace_of_quasiSeparated T.B.Z.π
  exact singleSlope (T.big l (Nat.le_succ l)) L

theorem Twisted.kernelSlope_spec (L : T.B.Z.X.Line) :
    0 < T.kernelSlope L ∧ Eff ((T.B.twist D l)^(T.kernelSlope L - 1) / L) ∧
      Big ((T.B.twist D l)^T.kernelSlope L / L) := by
  have := T.B.proj
  have := IsProjective.isProper T.B.Z.π
  have := QuasiCompact.compactSpace_of_compactSpace T.B.Z.π
  have := quasiSeparatedSpace_of_quasiSeparated T.B.Z.π
  exact singleSlope_spec (T.big l (Nat.le_succ l)) L

variable {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
local notation "k₀" => Chain.lastOrder (Chain.ofGrading C) i hi

/-- Fix the actual boundary-cleared map independently of `L`, `s` and `b`. -/
def Twisted.terminalMap : (T.B.twist D l).toMod.Hom
    (((Chain.ofGrading C).θ k₀).ker.mod.tensor (power (cotangent T.B.Z.π) k₀)) := by
  have hk := (Chain.ofGrading C).lastOrder_last i hi
  exact (hk.clear (sncn_of_dim T.B.active_snc) (grading_piece_vb C hb _ hk.1)
    (hk.1.trans hlen)).choose

theorem Twisted.terminalMap_spec : (Chain.ofGrading C).Cleared i T.B.active_snc l k₀
    (T.terminalMap C i hi hlen hb) := by
  have hk := (Chain.ofGrading C).lastOrder_last i hi
  exact (hk.clear (sncn_of_dim T.B.active_snc) (grading_piece_vb C hb _ hk.1)
    (hk.1.trans hlen)).choose_spec

/-- The one sheaf tested for generation. Its kernel presentation is automatic. -/
def Twisted.terminalPower (L : T.B.Z.X.Line) (s b : ℕ) : ModSh.{0,0,0} T.B.Z.X.𝒪 := by
  have := LocallyOfFiniteType.isLocallyNoetherian T.B.Z.π
  exact (dualPower (T.B.grading_kernel_fp C hb.fp k₀) (s*b)).twist (L^b)

theorem Twisted.terminalPower_fp (L : T.B.Z.X.Line) (s b : ℕ) :
    (T.terminalPower C i hi hb L s b).FP := by
  have := LocallyOfFiniteType.isLocallyNoetherian T.B.Z.π
  exact (dualPower_fp (T.B.grading_kernel_fp C hb.fp k₀) (s*b)).twist (L^b)

/-- Non-annihilation only on the contraction image of the terminal map. -/
def Twisted.terminalImageTest (L : T.B.Z.X.Line) (s b : ℕ) : Prop := by
  have := LocallyOfFiniteType.isLocallyNoetherian T.B.Z.π
  exact SeesImage (T.B.grading_kernel_fp C hb.fp k₀) (L^b) (s*b)
    (contractionImage (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀)
      (T.terminalMap C i hi hlen hb))

theorem Twisted.terminalImageTest_of_generated (L : T.B.Z.X.Line) (s b : ℕ)
    (hg : GeneratedAtGeneric (T.terminalPower C i hi hb L s b)) :
    T.terminalImageTest C i hi hlen hb L s b := by
  have := LocallyOfFiniteType.isLocallyNoetherian T.B.Z.π
  have : CharZero T.B.Z.X.Fn := charZero_of_injective_ringHom T.B.Z.π.spFn.injective
  have hm := power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀
  have hp := grading_piece_vb C hb k₀ ((Chain.ofGrading C).lastOrder_last i hi).1
  obtain ⟨a, ha⟩ := generic_kernel_tensor ((Chain.ofGrading C).θ k₀) hp hm (T.terminalMap C i hi hlen hb)
    (T.terminalMap_spec C i hi hlen hb).1
  exact contraction_sees_of_generated (hK := T.B.grading_kernel_fp C hb.fp k₀)
    (d := s*b) (A := L^b) hm (T.terminalMap C i hi hlen hb) ha hg

/-- With an explicit exponent witness, the required slope is simply `n+1`. -/
theorem Twisted.big_of_singleImage_of_eff (L : T.B.Z.X.Line) {n : ℕ}
    (he : Eff ((T.B.twist D l)^n / L))
    (h : ∃ b : ℕ, 0 < b ∧ T.terminalImageTest C i hi hlen hb L (n+1) b) :
    Big (canonical T.B.Z.π) := by
  have := T.B.proj
  have := T.B.active_snc.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian T.B.Z.π
  obtain ⟨b, hb', ht⟩ := h
  exact big_of_single_image_arc (hK := T.B.grading_kernel_fp C hb.fp k₀)
    (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₀) (T.terminalMap C i hi hlen hb)
    (big_succ_div (T.big l (Nat.le_succ l)) he) hb' ht

/-- One actual non-annihilation test; no generation or weak positivity assumed. -/
theorem Twisted.big_of_singleImage_arc (L : T.B.Z.X.Line)
    (h : ∃ b : ℕ, 0 < b ∧ T.terminalImageTest C i hi hlen hb L (T.kernelSlope L) b) :
    Big (canonical T.B.Z.π) := by
  obtain ⟨hs, he, _⟩ := T.kernelSlope_spec L
  apply T.big_of_singleImage_of_eff C i hi hlen hb L he
  rwa [Nat.sub_add_cancel hs]

include hlen in
/-- Alternatively, one instance of generic generation of the twisted reflexive
power of the dual of the unique terminal kernel suffices. -/
theorem Twisted.big_of_singleSlope_arc (L : T.B.Z.X.Line)
    (h : ∃ b : ℕ, 0 < b ∧ GeneratedAtGeneric (T.terminalPower C i hi hb L (T.kernelSlope L) b)) :
    Big (canonical T.B.Z.π) := by
  obtain ⟨b, hb', hg⟩ := h
  exact T.big_of_singleImage_arc C i hi hlen hb L
    ⟨b, hb', T.terminalImageTest_of_generated C i hi hlen hb L _ b hg⟩

#print axioms Twisted.kernelSlope_spec
#print axioms Twisted.terminalMap_spec
#print axioms Twisted.terminalPower_fp
#print axioms Twisted.terminalImageTest_of_generated
#print axioms Twisted.big_of_singleImage_of_eff
#print axioms Twisted.big_of_singleImage_arc
#print axioms Twisted.big_of_singleSlope_arc
end Positive.Active.SelectedFrame.Restriction
end
