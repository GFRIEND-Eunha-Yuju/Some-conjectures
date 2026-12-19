import WholeCoverSaturation
import PositiveActionPullback

/-! # The invariant map on a cartesian patch of an equivariant cover

The pullback transports the point of the base open and keeps the sheet of the
second projection fixed.  The given action on the whole cover needs to agree
with this transport on one universal arrow scheme, not on a family of tests.
Equality after projection to the base of the cover would not suffice. -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole.AtlasAction
noncomputable section

variable {S B N V O A' : Scheme.{0}} {D : Atlas S} {a : N ⟶ D.U} {π : N ⟶ B}
  (A : AtlasAction D a π) {M : N.Opens} {g : M.toScheme ⟶ O}

/-- The uniquely determined endpoint in the saturated open. -/
def openTransport (hM : A.Saturated M) : pullback D.t (M.ι ≫ a) ⟶ M.toScheme :=
  (A.open_lift M hM).choose

theorem openTransport_carries (hM : A.Saturated M) :
    Carries A.act (pullback.fst D.t (M.ι ≫ a)) (pullback.snd D.t (M.ι ≫ a) ≫ M.ι)
      (A.openTransport hM ≫ M.ι) :=
  (A.open_lift M hM).choose_spec

@[reassoc] theorem openTransport_ι (hM : A.Saturated M) :
    A.openTransport hM ≫ M.ι = actionPullbackMap D.t a M.ι rfl ≫ A.act := by
  obtain ⟨_, he⟩ := A.openTransport_carries hM
  exact he.symm

/-- Testing on the universal arrow suffices even for nonreduced test schemes. -/
theorem invariant_iff_openTransport (hM : A.Saturated M) (g : M.toScheme ⟶ O) :
    A.Invariant M g ↔ A.openTransport hM ≫ g = pullback.snd D.t (M.ι ≫ a) ≫ g := by
  refine ⟨fun hg => hg (A.openTransport_carries hM), ?_⟩
  intro he P s x y hxy
  have e : s ≫ D.t = x ≫ M.ι ≫ a := by rw [← Category.assoc]; exact (A.ends hxy).1
  let u := pullback.lift s x e
  have hu := A.pre (A.openTransport_carries hM) u
  rw [pullback.lift_fst, pullback.lift_snd_assoc] at hu
  have hy : y = u ≫ A.openTransport hM := by
    rw [← cancel_mono M.ι, Category.assoc]
    exact A.unique hxy hu
  rw [hy, Category.assoc, he, pullback.lift_snd_assoc]

variable {q : V ⟶ N} {r : A' ⟶ O} {f : (q ⁻¹ᵁ M).toScheme ⟶ A'}

local notation "K" => actionPullbackMap D.t (M.ι ≫ a) (q ∣_ M) (morphismRestrict_ι_assoc q M a)

/-- Base change of transport: first move in `M`, then pair the endpoint with
exactly the original `A'`-coordinate. This construction does not use `C`. -/
def pullTransport (hM : A.Saturated M) (hg : A.Invariant M g)
    (sq : IsPullback (q ∣_ M) f g r) : pullback D.t ((q ⁻¹ᵁ M).ι ≫ q ≫ a) ⟶ (q ⁻¹ᵁ M).toScheme :=
  sq.lift (K ≫ A.openTransport hM) (pullback.snd D.t ((q ⁻¹ᵁ M).ι ≫ q ≫ a) ≫ f) (by
    rw [Category.assoc, hg (A.openTransport_carries hM), actionPullbackMap_snd_assoc,
      sq.w, Category.assoc])

@[reassoc] theorem pullTransport_fst (hM : A.Saturated M) (hg : A.Invariant M g)
    (sq : IsPullback (q ∣_ M) f g r) :
    A.pullTransport hM hg sq ≫ (q ∣_ M) = K ≫ A.openTransport hM :=
  sq.lift_fst ..

@[reassoc] theorem pullTransport_snd (hM : A.Saturated M) (hg : A.Invariant M g)
    (sq : IsPullback (q ∣_ M) f g r) :
    A.pullTransport hM hg sq ≫ f = pullback.snd D.t ((q ⁻¹ᵁ M).ι ≫ q ≫ a) ≫ f :=
  sq.lift_snd ..

variable {A} {C : AtlasAction D (q ≫ a) (q ≫ π)}

/-- Equivariance already determines the first coordinate on the open. -/
theorem Equivariant.openTransport_comp (hq : C.Equivariant A q) (hM : A.Saturated M) :
    C.openTransport (hq.saturated_preimage hM) ≫ (q ∣_ M) = K ≫ A.openTransport hM := by
  have hu := hq (C.openTransport_carries (hq.saturated_preimage hM))
  simp only [Category.assoc] at hu
  have hv := A.pre (A.openTransport_carries hM) K
  rw [actionPullbackMap_fst, actionPullbackMap_snd_assoc, morphismRestrict_ι] at hv
  rw [← cancel_mono M.ι, Category.assoc, morphismRestrict_ι, Category.assoc]
  exact A.unique hu hv

/-- The comparison is a single equality of maps to `V` on the universal
arrow scheme over `L`. Conversely, invariance forces that very comparison
by uniqueness in the cartesian square. -/
theorem Equivariant.pull_square_iff_invariant (hq : C.Equivariant A q) (hM : A.Saturated M)
    (hg : A.Invariant M g) (sq : IsPullback (q ∣_ M) f g r) :
    actionPullbackMap D.t (q ≫ a) (q ⁻¹ᵁ M).ι rfl ≫ C.act = A.pullTransport hM hg sq ≫ (q ⁻¹ᵁ M).ι ↔
      C.Invariant (q ⁻¹ᵁ M) f := by
  have hL := hq.saturated_preimage hM
  rw [← C.openTransport_ι hL, cancel_mono (q ⁻¹ᵁ M).ι, C.invariant_iff_openTransport hL f]
  constructor
  · intro he
    rw [he, A.pullTransport_snd]
  · intro he
    apply sq.hom_ext
    · rw [A.pullTransport_fst]
      exact hq.openTransport_comp hM
    · rw [A.pullTransport_snd]
      exact he

/-- The patch is saturated and its second projection invariant. Surjectivity
of `g` survives base change and hence implies dominance of this projection.
No cover property of `r` is needed for these conclusions. -/
theorem Equivariant.pull_invariant (hq : C.Equivariant A q) (hM : A.Saturated M)
    (hg : A.Invariant M g) (sq : IsPullback (q ∣_ M) f g r)
    (hc : actionPullbackMap D.t (q ≫ a) (q ⁻¹ᵁ M).ι rfl ≫ C.act = A.pullTransport hM hg sq ≫ (q ⁻¹ᵁ M).ι) :
    C.Saturated (q ⁻¹ᵁ M) ∧ C.Invariant (q ⁻¹ᵁ M) f ∧ (Surjective g → IsDominant f) := by
  refine ⟨hq.saturated_preimage hM, (hq.pull_square_iff_invariant hM hg sq).mp hc, ?_⟩
  intro hs
  have : Surjective f := MorphismProperty.of_isPullback (P := @Surjective) sq hs
  infer_instance

end
end Positive.Whole.AtlasAction

#print axioms Positive.Whole.AtlasAction.Equivariant.pull_invariant

#print axioms Positive.Whole.AtlasAction.Equivariant.pull_square_iff_invariant
