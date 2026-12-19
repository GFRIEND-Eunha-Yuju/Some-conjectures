import DengReflexive
import DengTensorSheet

/-! # The open-set form of the weak positivity input

All the witnesses below are sections on X, not sections on the generating
open. In particular we may specialize the open, but we may not replace the
sections by a basis of the vector space at the generic point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace KernelSym
variable {X : Scheme.{0}} [IsIntegral X] {M : ModSh.{0,0,0} X.𝒪}
local notation "η" => genericPoint X

/-- A finite family of sections on the whole model generating on a
nonempty open. Its cardinality and the open may depend on the power. -/
def SpansOpen (M : ModSh.{0,0,0} X.𝒪) : Prop :=
  ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∃ I : Finset M.Sections, ∀ x ∈ U,
    Submodule.span (X.𝒪 x) ((fun a : M.Sections => a x ()) '' (I : Set M.Sections)) = ⊤

theorem SpansOpen.generic (h : SpansOpen M) : GeneratedAtGeneric M := by
  obtain ⟨U,ho,hu,I,hs⟩ := h
  have hx : η ∈ U := ((genericPoint_spec X).mem_open_set_iff ho).mpr (by simpa using hu)
  exact top_unique ((hs η hx).ge.trans (Submodule.span_mono (Set.image_subset_range _ _)))

omit [IsIntegral X] in
/-- Even generation at one point gives a finite family and an open on
which it works, provided the sheaf is of finite type at that point. -/
theorem spansOpen_of_point (x : X) (hf : M.FTAt x)
    (h : Submodule.span (X.𝒪 x) (Set.range fun a : M.Sections => a x ()) = ⊤) :
    SpansOpen M := by
  obtain ⟨I,hi⟩ := hf.eventually_span_finset (s := fun a : M.Sections => fun y => a y ())
    (fun a => a.isGlobal.regAt x) h
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hi
  exact ⟨U,ho,⟨x,hx⟩,I,fun _ hy => hu hy⟩

theorem spansOpen_iff_generic (hf : M.FTAt η) : SpansOpen M ↔ GeneratedAtGeneric M :=
  ⟨SpansOpen.generic,spansOpen_of_point η hf⟩

/-- The nonempty open in the definition of weak positivity need not have
been supplied with a finite subfamily. -/
theorem generic_of_open {U : Set X} (ho : IsOpen U) (hu : U.Nonempty)
    (h : ∀ x ∈ U, Submodule.span (X.𝒪 x) (Set.range fun a : M.Sections => a x ()) = ⊤) :
    GeneratedAtGeneric M :=
  h η (((genericPoint_spec X).mem_open_set_iff ho).mpr (by simpa using hu))
end KernelSym
open KernelSym
variable {X : Scheme.{0}} [IsIntegral X] {K : ModSh.{0,0,0} X.𝒪}

/-- Formulation using reflexive symmetric powers, with no chosen
polarization. An auxiliary ample line is quantified before the slope.
We only ask for generation on some nonempty open for each slope. -/
def WeakDual (K : ModSh.{0,0,0} X.𝒪) : Prop :=
  ∃ hK : K.FP, ∀ T : X.Line, T.IsAmple → ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧
    ∃ hp : (symSheaf (hK.ihom X.𝒪.self) (s*b)).FP, ∃ hd : (hp.ihom X.𝒪.self).FP,
      SpansOpen ((hull hp hd).twist (T^b))

/-- The actual complex projective structure supplies both the ample twist
and characteristic zero. There is no assumption on local freeness of K. -/
theorem WeakDual.dualTests (h : WeakDual K) (π : X ⟶ Sp ℂ) [IsProjective π] : DualTests K := by
  have : IsProper π := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨T,hT⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨hK,h⟩ := h
  apply ReflexiveGeneration.dualTests (hK := hK) (T := T)
  intro s hs
  obtain ⟨b,hb,hp,hd,hopen⟩ := h T hT.isAmple s hs
  exact ⟨b,hb,hp,hd,hopen.generic⟩

#print axioms KernelSym.spansOpen_iff_generic
#print axioms WeakDual.dualTests
end Positive.Active.Deng
