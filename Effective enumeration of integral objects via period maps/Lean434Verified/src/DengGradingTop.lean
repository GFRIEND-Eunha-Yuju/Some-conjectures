import DengArcSheet

/-! # Vector bundles on the actual Hodge summands in §4.3

`Grading.source` adds up contraction sources, not the graded sheaves.  We use a
splitting of the latter as sheaves, not a splitting of their generic fibres.
The last target need not occur as the source of any arrow.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} {V E M : ModSh.{0,0,0} X.𝒪}

private theorem split_presentation {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (p : A →ₗ[R] B) (j : B →ₗ[R] A) (h : Function.LeftInverse p j) :
    Function.Surjective p ∧ Function.Exact ((LinearMap.id : A →ₗ[R] A) - j.comp p) p := by
  refine ⟨h.surjective, fun v ↦ ⟨fun hv ↦ ⟨v, ?_⟩, ?_⟩⟩
  · simp [hv]
  · rintro ⟨w, rfl⟩
    simp [h (p w)]

/-- A locally split summand of a vector bundle is a vector bundle at `x`.
In a frame the complement projector presents the summand by two finite free
sheaves. Flatness of the stalk alone would not give a local trivialization. -/
theorem vbAt_of_retract {x : X} (hV : V.VBAt x)
    {j : ∀ y, E y →ₗ[X.𝒪 y] V y} {p : ∀ y, V y →ₗ[X.𝒪 y] E y}
    (hj : E.HomRegAt V x j) (hp : V.HomRegAt E x p)
    (hs : ∀ᶠ y in 𝓝 x, Function.LeftInverse (p y) (j y)) : E.VBAt x := by
  have hflat : Module.Flat (X.𝒪 x) (E x) := by
    have := hV.free
    exact Module.Flat.of_retract (j x) (p x) (LinearMap.ext hs.self_of_nhds)
  let : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.Os x))
  refine ModSh.FPAt.vbAt_of_flat ?_ hflat
  obtain ⟨ι, hι, h⟩ := hV
  obtain ⟨g, hg, hb⟩ := ModSh.freeAt_iff.mp h
  obtain ⟨t, ht, hi⟩ := hg.exists_inverse hb
  have he := (hi.and hs).mono fun y hy ↦
    split_presentation ((p y).comp (g y)) ((t y).comp (j y)) (fun v ↦ by
      change p y (g y (t y (j y v))) = v
      rw [hy.1.2 _, hy.2 _])
  exact ⟨ι, ι, hι, hι, ModSh.presAt_iff.mpr ⟨_, _, hp.comp hg,
    ((X.𝒪.free ι).homRegAt_id x).sub ((ht.comp hj).comp (hp.comp hg)),
    he.mono fun _ h ↦ h.1, he.mono fun _ h ↦ h.2⟩⟩

/-- Global retraction, with no Noetherian or coherence hypothesis on the summand. -/
theorem vb_of_retract (hV : V.VB) (j : E.Hom V) (p : V.Hom E)
    (hs : p.comp j = ModSh.Hom.id E) : E.VB := by
  intro x
  apply vbAt_of_retract (hV x) (j.homRegAt x) (p.homRegAt x)
  exact .of_forall fun y v ↦ congrArg (fun f ↦ f.stalk y v) hs

/-- The coordinate summands of any finite algebraic splitting, including zero blocks. -/
theorem vb_of_split {ι : Type} [Finite ι] {P : ι → ModSh.{0,0,0} X.𝒪}
    (hV : V.VB) (e : V.Equiv (ModSh.pi P)) (a : ι) : (P a).VB := by
  classical
  have hP := hV.of_bijective e.toHom (fun x ↦ (e x).bijective)
  apply vb_of_retract hP (ModSh.single P a) (ModSh.proj P a)
  ext x v
  simp

/-- Each true graded piece appears exactly once; the zero-arrow padding is omitted. -/
def Chain.gradedTotal (C : Chain M E) : ModSh.{0,0,0} X.𝒪 :=
  ModSh.pi (fun j : Fin (C.p₀ + 1) ↦ C.piece j.val)

theorem Chain.piece_vb_of_split (C : Chain M E) (hV : V.VB) (e : V.Equiv C.gradedTotal)
    (j : ℕ) (hj : j ≤ C.p₀) : (C.piece j).VB :=
  vb_of_split (P := fun i : Fin (C.p₀ + 1) ↦ C.piece i.val) hV e ⟨j, Nat.lt_succ_of_le hj⟩

theorem Chain.last_vb_of_split (C : Chain M E) (hV : V.VB) (e : V.Equiv C.gradedTotal) :
    (C.piece C.p₀).VB :=
  C.piece_vb_of_split hV e _ le_rfl

/-- The dual frame is regular: its coordinates are those of the inverse
local trivialization. In particular no Noetherian assumption is needed. -/
theorem dual_vbOfRank {n : ℕ} (h : E.VBOfRank n) : (h.fp.ihom X.𝒪.self).VBOfRank n := by
  intro x
  obtain ⟨g, hg, hb⟩ := ModSh.freeAt_iff.mp (h x)
  obtain ⟨t, ht, hi⟩ := hg.exists_inverse hb
  refine ModSh.freeAt_iff_basis.mpr ⟨fun i y ↦ (Finsupp.lapply i).comp (t y), ?_, ?_⟩
  · intro i
    exact h.fp.regAt_ihom.mpr
      (((ModSh.homRegOn_lapply (R := X.𝒪) i).homRegAt Filter.univ_mem).comp ht)
  · filter_upwards [hi] with y hy
    let b := Module.Basis.ofRepr
      (LinearEquiv.ofLinearMap (t y) (g y) (LinearMap.ext hy.1) (LinearMap.ext hy.2))
    refine ⟨b.dualBasis, fun i ↦ LinearMap.ext fun v ↦ ?_⟩
    exact b.dualBasis_apply i v

variable [IsIntegral X] {F : ModSh.{0,0,0} X.𝒪}

/-- Use the actual target dual for the auxiliary contraction functionals.
The input Higgs map is unchanged, including in rank zero. -/
def arrowOfBundles (hE : E.VB) (hF : F.VB) (θ : E.Hom (F.tensor M)) : Arrow M E F where
  G := hF.fp.ihom X.𝒪.self
  p := Module.finrank (X.𝒪 (genericPoint X)) (E (genericPoint X))
  q := Module.finrank (X.𝒪 (genericPoint X)) (F (genericPoint X))
  hE := rank_of_vb hE
  hG := dual_vbOfRank (rank_of_vb hF)
  θ := θ
  ev := hF.fp.eval X.𝒪.self
  sep := by
    intro u v he
    obtain ⟨b⟩ := (rank_of_vb hF).exists_basis (genericPoint X)
    exact b.ext_elem fun i ↦ he (b.coord i)

/-- Build the string in descending Hodge order from the adjacent maps
`P (j+1) → P j ⊗ M`. A nonempty string has degrees `0,...,n+1`. -/
def gradingOfBlocks : ∀ {n : ℕ} (P : Fin (n + 2) → ModSh.{0,0,0} X.𝒪),
    (∀ j, (P j).VB) →
    (∀ j : Fin (n + 1), (P j.succ).Hom ((P j.castSucc).tensor M)) →
    Grading M (P (Fin.last (n + 1)))
  | 0, _, hP, θ => .last (arrowOfBundles (hP 1) (hP 0) (θ 0))
  | n + 1, P, hP, θ =>
    .cons (arrowOfBundles (hP (Fin.last (n + 1)).succ) (hP (Fin.last (n + 1)).castSucc)
      (θ (Fin.last (n + 1))))
      (gradingOfBlocks (fun j ↦ P j.castSucc) (fun j ↦ hP j.castSucc) (fun j ↦ θ j.castSucc))

variable {n : ℕ} (P : Fin (n + 2) → ModSh.{0,0,0} X.𝒪) (hP : ∀ j, (P j).VB)
    (θ : ∀ j : Fin (n + 1), (P j.succ).Hom ((P j.castSucc).tensor M))

/-- The number of actual arrows and the identity of the terminal summand,
not a numerical bound assumed separately on the chain. -/
theorem gradingOfBlocks_spec :
    let C := Chain.ofGrading (gradingOfBlocks P hP θ)
    C.p₀ = n + 1 ∧ C.piece C.p₀ = P 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := ih (fun j ↦ P j.castSucc) (fun j ↦ hP j.castSucc) (fun j ↦ θ j.castSucc)
    exact ⟨congrArg Nat.succ h.1, h.2⟩

theorem gradingOfBlocks_last_vb :
    let C := Chain.ofGrading (gradingOfBlocks P hP θ)
    (C.piece C.p₀).VB := by
  dsimp only
  rw [(gradingOfBlocks_spec P hP θ).2]
  exact hP 0

#print axioms vbAt_of_retract
#print axioms vb_of_retract
#print axioms vb_of_split
#print axioms Chain.piece_vb_of_split
#print axioms Chain.last_vb_of_split
#print axioms dual_vbOfRank
#print axioms arrowOfBundles
#print axioms gradingOfBlocks
#print axioms gradingOfBlocks_spec
#print axioms gradingOfBlocks_last_vb
end Positive.Active.Deng

open Set Filter Topology CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.SelectedFrame.Restriction
open Deng Higgs OrderComparison Resolved PathGeneration.LocalSystem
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
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {Q : FinitePatch J}
    {F : SelectedFrame G H L f Q} {r : F.Restriction} {W : WindowCompletion Q.O}
    {D : W.T.X.Line} {l : ℕ}

/-- Existing grading, with a splitting of its actual total vector bundle.
The auxiliary contraction source of `C` is not used as the total. -/
theorem Twisted.big_of_kernelSpans_arc_of_split (T : r.Twisted W D l)
    {U V : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hV : V.VB) (e : V.Equiv (Chain.ofGrading C).gradedTotal)
    (h : ∀ k, (Chain.ofGrading C).Last i k →
      T.B.kernelSpans C ((Chain.ofGrading C).last_vb_of_split hV e) k) :
    Big (canonical T.B.Z.π) :=
  T.big_of_kernelSpans_arc C i hi hlen ((Chain.ofGrading C).last_vb_of_split hV e) h

/-- For weight `l+1`, take the actual Hodge summands indexed by `0,...,l+1`
and their degree-lowering maps. Neither graded local freeness, auxiliary dual
bundles nor a length bound are separate inputs. Terminal generation is still needed. -/
theorem Twisted.big_of_kernelSpans_arc_of_blocks (T : r.Twisted W D (l + 1))
    {V : ModSh.{0,0,0} T.B.Z.X.𝒪} (P : Fin (l + 2) → ModSh.{0,0,0} T.B.Z.X.𝒪)
    (hV : V.VB) (e : V.Equiv (ModSh.pi P))
    (θ : ∀ j : Fin (l + 1), (P j.succ).Hom
      ((P j.castSucc).tensor (logCotangent T.B.Z.π T.B.boundary.divisor)))
    (i : (T.B.μ.hom.lineMap D).toMod.Hom (P (Fin.last (l + 1)))) (hi : i ≠ 0)
    (h : let hP := vb_of_split hV e
         let C := gradingOfBlocks P hP θ
         ∀ k, (Chain.ofGrading C).Last i k →
           T.B.kernelSpans C (gradingOfBlocks_last_vb P hP θ) k) : Big (canonical T.B.Z.π) := by
  let hP := vb_of_split hV e
  exact T.big_of_kernelSpans_arc (gradingOfBlocks P hP θ) i hi
    (gradingOfBlocks_spec P hP θ).1.le (gradingOfBlocks_last_vb P hP θ) h

#print axioms Twisted.big_of_kernelSpans_arc_of_split
#print axioms Twisted.big_of_kernelSpans_arc_of_blocks
end Positive.Active.SelectedFrame.Restriction
end
