import Q473.CountBridge.Problems
import Q473.CountBridge.Dimension
import Q473.CountBridge.Finiteness
import Q473.CountBridge.Shrink

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace Q473.Height

namespace Q473.CountBridge
universe u

variable {k : Type u} [Field k]

def Problem.rankBelow (P : Problem k) (r d : ℕ) : Prop :=
  (∀ t ∈ P.parameters, topologicalKrullDim
    {y : {z : P.X // P.x z = t} // y.val ∈ P.locus} < r) ∧
    topologicalKrullDim P.parameters < d

/-- Geometry of one smooth stratum after splitting the components.
The family of proper slices is allowed to have larger parameter dimension. -/
structure SmoothStratum (admissible : Problem k → Prop) (r d : ℕ) where
  X : Scheme.{u}
  B : Scheme.{u}
  x : X ⟶ B
  β : B ⟶ ptSpec k
  smooth : Smooth x
  irreducible : IrreducibleSpace B
  fiberRank : ℕ
  baseRank : ℕ
  hf : fiberRank < r
  hb : baseRank < d
  dimBase : topologicalKrullDim B = baseRank
  dimFibers : ∀ t : B, topologicalKrullDim {z : X // x z = t} ≤ fiberRank
  integralSlices : ∀ n (t : power x n),
    IrreducibleSpace {z : power x (n+1) // forget x n z = t}
  dimSlices : ∀ n (t : power x n), topologicalKrullDim
    {z : power x (n+1) // forget x n z = t} ≤ fiberRank
  finDim : ∀ n, ∃ m : ℕ, topologicalKrullDim (power x n) < m
  eligibleBase : ∀ Z : Set B, IsClosed Z → Z ≠ Set.univ → admissible (onParameters x β Z)
  eligibleSlice : ∀ n Z, IsClosed Z → Z ≠ Set.univ → admissible (onSlice x β n Z)

/-- A specialized dominant map on an open of a base change of one power.
The target predicate will be supplied by the height argument. -/
structure PowerMap {X B : Scheme.{u}} (x : X ⟶ B) (β : B ⟶ ptSpec k)
    (target : ∀ (T Z : Scheme.{u}), (Z ⟶ T) → Prop) where
  n : ℕ
  L : Type u
  field : Field L
  alg : letI := field; Algebra k L
  finite : letI := field; letI := alg; FiniteDimensional k L
  Z : Scheme.{u}
  U : Scheme.{u}
  z : letI := field; Z ⟶ ptSpec L
  ok : letI := field; target _ _ z
  i : letI := field; letI := alg; U ⟶ pullback (base x n ≫ β) (Spec.algebraMap k L)
  openImm : letI := field; letI := alg; IsOpenImmersion i
  p : U ⟶ Z
  dominant : IsDominant p
  commutes : letI := field; letI := alg; p ≫ z =
    i ≫ pullback.snd (base x n ≫ β) (Spec.algebraMap k L)

variable {admissible : Problem k → Prop} {r d : ℕ}
variable {target : ∀ (T Z : Scheme.{u}), (Z ⟶ T) → Prop}

def LangFor (target : ∀ (T Z : Scheme.{u}), (Z ⟶ T) → Prop) : Prop :=
  ∀ {T Z : Scheme.{u}} (z : Z ⟶ T), target _ _ z → ¬ Dense (sectionPoints z)

theorem SmoothStratum.nondense (F : SmoothStratum admissible r d)
    (m : PowerMap F.x F.β target) (lang : LangFor target) :
    ∃ n, ¬ Dense (sectionPoints (base F.x n ≫ F.β)) := by
  letI := m.field
  letI := m.alg
  letI := m.openImm
  letI := m.dominant
  letI : Subsingleton (ptSpec k) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)⟩
  letI : Subsingleton (ptSpec m.L) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (CommRingCat.of m.L)).injective
      (Subsingleton.elim (α := PrimeSpectrum m.L) _ _)⟩
  refine ⟨m.n, not_dense_of_base_change _ (Spec.algebraMap k m.L) ?_⟩
  exact not_dense_of_dominant_open _ m.z m.i m.p m.commutes (lang _ m.ok)

def LowerBounds (admissible : Problem k → Prop) (r d : ℕ) : Prop :=
  ∀ a b : ℕ, (a < r ∨ (a = r ∧ b < d)) → ∀ P : Problem k,
    admissible P → P.rankBelow a b → P.Bounded

theorem SmoothStratum.bound_if_dense (F : SmoothStratum admissible r d)
    (maps : Dense (sectionPoints F.β) → Nonempty (PowerMap F.x F.β target))
    (lang : LangFor target)
    (ih : LowerBounds admissible r d) : UniformFiberBound F.x F.β := by
  let := F.smooth
  let := F.irreducible
  let : Subsingleton (ptSpec k) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)⟩
  have hp : ∃ n, ¬ Dense (sectionPoints (base F.x n ≫ F.β)) := by
    by_cases h : Dense (sectionPoints F.β)
    · obtain ⟨m⟩ := maps h
      exact F.nondense m lang
    · refine ⟨0, ?_⟩
      change ¬ Dense (sectionPoints (𝟙 F.B ≫ F.β))
      rw [Category.id_comp]
      exact h
  refine uniform_of_nondense_power F.x F.β (baseBounds_of_problems _ _ ?_)
    (sliceBounds_of_problems _ _ ?_) (forget_isOpenMap_of_smooth F.x) hp
  · intro Z hZ hprop
    apply ih r F.baseRank (.inr ⟨rfl, F.hb⟩) _ (F.eligibleBase Z hZ hprop)
    constructor
    · intro t _
      have h := topologicalKrullDim_subspace_le {z : F.X // F.x z = t} Set.univ
      exact h.trans_lt ((F.dimFibers t).trans_lt (Nat.cast_lt.mpr F.hf))
    · exact (dim_lt_of_closed hZ hprop F.dimBase).trans_eq F.dimBase
  · intro n Z hZ hprop
    obtain ⟨b, hb⟩ := F.finDim n
    apply ih F.fiberRank b (.inl F.hf) _ (F.eligibleSlice n Z hZ hprop)
    constructor
    · intro t ht
      let := F.integralSlices n t
      rcases lt_or_eq_of_le (F.dimSlices n t) with hlt | heq
      · exact (topologicalKrullDim_subspace_le
          {z : power F.x (n+1) // forget F.x n z = t} {y | y.val ∈ Z}).trans_lt hlt
      · exact (dim_lt_fiber (p := forget F.x n) (x := t) hZ ht heq).trans_eq heq
    · exact (topologicalKrullDim_subspace_le (power F.x n) _).trans_lt hb

theorem SmoothStratum.bound (F : SmoothStratum admissible r d)
    (m : PowerMap F.x F.β target) (lang : LangFor target)
    (ih : LowerBounds admissible r d) : UniformFiberBound F.x F.β :=
  F.bound_if_dense (fun _ => ⟨m⟩) lang ih

end Q473.CountBridge
