import DengWeightSplit

/-! # Deng 2.9(i): zero-weight Hodge summands of different ranks

The total coordinate set is `Σ i, κ i`, with no padding and no choice of a
coordinate in any `κ i`. Only the set of grades must be finite. We use the
square-sum comparison from `DengWeightSplit` and reconstruct germs by evaluating
the representative of the summand indexed by the first Sigma coordinate.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped DirectSum
namespace Positive.Active.Deng.Graded
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] {κ : ι → Type*}

/-- Equality of finitely many restricted germs gives equality of the Sigma-indexed
vector germs. We intersect neighbourhoods over grades, not over coordinates. -/
theorem germ_ext {X : Type*} {l : Filter X} {g h : Germ l ((Σ i, κ i) → ℂ)}
    (he : ∀ i, Germ.map (fun v k ↦ v ⟨i, k⟩) g = Germ.map (fun v k ↦ v ⟨i, k⟩) h) :
    g = h := by
  revert he
  refine Germ.inductionOn₂ g h ?_
  intro t u he
  have hh (i : ι) : (fun p k ↦ t p ⟨i, k⟩) =ᶠ[l] (fun p k ↦ u p ⟨i, k⟩) :=
    Germ.coe_eq.mp (he i)
  apply Germ.coe_eq.mpr
  filter_upwards [eventually_all.mpr hh] with p hp
  funext ⟨i, k⟩
  exact congrFun (hp i) k

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {V : OffOn D U → Type*} {W : ι → OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ i p, SeminormedAddCommGroup (W i p)] [∀ i p, NormedSpace ℂ (W i p)]
  {m : (p : OffOn D U) → ((Σ i, κ i) → ℂ) →ₗ[ℂ] V p}
  {n : (i : ι) → (p : OffOn D U) → (κ i → ℂ) →ₗ[ℂ] W i p}
  {s : OffOn D U → (Σ i, κ i) → ℂ}

/-- Growth for a fixed local equation, using Pythagoras only along `s`. -/
theorem slow_split_iff (a : Equation D y) (he : ∀ᶠ p in punctOn D y U,
    ‖m p (s p)‖ ^ 2 = ∑ i, ‖n i p (fun k ↦ s p ⟨i, k⟩)‖ ^ 2) :
    Slow (punctOn D y U) (fun p ↦ a.radius p.val.val) (fun p ↦ ‖m p (s p)‖) ↔
      ∀ i, Slow (punctOn D y U) (fun p ↦ a.radius p.val.val)
        (fun p ↦ ‖n i p (fun k ↦ s p ⟨i, k⟩)‖) :=
  slow_iff_of_sq_eq_sum_sq (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _) he

/-- Section version on a single chart, with no change of trivialization. -/
theorem zeroWeight_split_iff (he : ∀ p, ‖m p (s p)‖ ^ 2 =
    ∑ i, ‖n i p (fun k ↦ s p ⟨i, k⟩)‖ ^ 2) :
    ZeroWeight m s ↔ ∀ i, ZeroWeight (n i) (fun p k ↦ s p ⟨i, k⟩) := by
  constructor
  · intro h i
    exact ⟨fun k p ↦ h.hol ⟨i, k⟩ p, fun z hz a ↦
      (Graded.slow_split_iff a (Eventually.of_forall he)).mp (h.slow z hz a) i⟩
  intro h
  exact ⟨fun j p ↦ (h j.1).hol j.2 p, fun z hz a ↦
    (Graded.slow_split_iff a (Eventually.of_forall he)).mpr fun i ↦ (h i).slow z hz a⟩

/-- The square-sum identity on the punctured germ of `s` propagates to all
nearby centres. No common growth constant for the summands is required. -/
theorem weightNear_split_iff (he : ∀ᶠ p in punctOn D y U,
    ‖m p (s p)‖ ^ 2 = ∑ i, ‖n i p (fun k ↦ s p ⟨i, k⟩)‖ ^ 2) :
    WeightNear m y s ↔ ∀ i, WeightNear (n i) y (fun p k ↦ s p ⟨i, k⟩) := by
  have hnear : ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U,
      ‖m p (s p)‖ ^ 2 = ∑ i, ‖n i p (fun k ↦ s p ⟨i, k⟩)‖ ^ 2 := by
    simp only [punctOn, punct, comap_comap, away, eventually_comap] at he ⊢
    exact eventually_nhds_nhdsWithin.mpr he
  constructor
  · intro h i
    constructor
    · filter_upwards [h.1] with p hp k using hp ⟨i, k⟩
    filter_upwards [hnear, h.2] with z hz hslow a
    exact (Graded.slow_split_iff a hz).mp (hslow a) i
  intro h
  constructor
  · filter_upwards [eventually_all.mpr (fun i ↦ (h i).1)] with p hp j using hp j.1 j.2
  filter_upwards [hnear, eventually_all.mpr (fun i ↦ (h i).2)] with z hz hslow a
  exact (Graded.slow_split_iff a hz).mpr fun i ↦ hslow i a

variable (horth : ∀ᶠ p in punctOn D y U, ∀ v,
  ‖m p v‖ ^ 2 = ∑ i, ‖n i p (fun k ↦ v ⟨i, k⟩)‖ ^ 2)

/-- The simultaneous coordinate restrictions are linear over the analytic local ring. -/
def weightSplitMap : weightStalk m y →ₗ[HolOs y] ((i : ι) → weightStalk (n i) y) where
  toFun g i := ⟨Germ.map (fun v k ↦ v ⟨i, k⟩) g.val, by
    obtain ⟨t, ht, he⟩ := g.property
    rw [← he]
    exact ⟨_, (Graded.weightNear_split_iff (horth.mono fun p hp ↦ hp (t p))).mp ht i, rfl⟩⟩
  map_add' := by
    rintro ⟨_, t, _, rfl⟩ ⟨_, u, _, rfl⟩
    funext i
    apply Subtype.ext
    rfl
  map_smul' := by
    rintro a ⟨_, t, _, rfl⟩
    funext i
    apply Subtype.ext
    rfl

/-- Each family of zero-weight component germs has a unique zero-weight lift. -/
def weightSplit : weightStalk m y ≃ₗ[HolOs y] ((i : ι) → weightStalk (n i) y) :=
  LinearEquiv.ofBijective (Graded.weightSplitMap horth) (by
    constructor
    · intro g h he
      apply Subtype.ext
      exact germ_ext fun i ↦ congrArg Subtype.val (congrFun he i)
    intro g
    choose t ht he using fun i ↦ (g i).property
    let u : OffOn D U → (Σ i, κ i) → ℂ := fun p j ↦ t j.1 p j.2
    have hu : WeightNear m y u :=
      (Graded.weightNear_split_iff (horth.mono fun p hp ↦ hp (u p))).mpr ht
    refine ⟨⟨_, u, hu, rfl⟩, ?_⟩
    funext i
    exact Subtype.ext (he i))

/-- Deng 2.9(i), weight zero: a direct sum of the actual component stalks. -/
def weightSplitDirectSum : weightStalk m y ≃ₗ[HolOs y] ⨁ i, ↥(weightStalk (n i) y) := by
  classical
  exact (Graded.weightSplit horth).trans (DirectSum.linearEquivFunOnFintype (HolOs y) ι _).symm

theorem weightSplitDirectSum_apply (g : weightStalk m y) (i : ι) :
    ((Graded.weightSplitDirectSum horth g) i).val = Germ.map (fun v k ↦ v ⟨i, k⟩) g.val := by
  classical
  rfl

/-- The inverse concatenates *any* chosen representatives of the summand germs. -/
theorem weightSplitDirectSum_symm_rep (g : ⨁ i, ↥(weightStalk (n i) y))
    {t : (i : ι) → OffOn D U → κ i → ℂ}
    (ht : ∀ i, (↑(t i) : Germ (punctOn D y U) (κ i → ℂ)) = (g i).val) :
    ((Graded.weightSplitDirectSum horth).symm g).val =
      ↑(fun (p : OffOn D U) (j : Σ i, κ i) ↦ t j.1 p j.2) := by
  apply germ_ext
  intro i
  rw [← Graded.weightSplitDirectSum_apply horth, LinearEquiv.apply_symm_apply]
  exact (ht i).symm

/-- A grade of rank zero contributes the zero germ, without deleting its index. -/
theorem weightSplitDirectSum_empty (g : weightStalk m y) (i : ι) [IsEmpty (κ i)] :
    (Graded.weightSplitDirectSum horth g) i = 0 := by
  apply Subtype.ext
  change ((Graded.weightSplitDirectSum horth g) i).val = 0
  rw [Graded.weightSplitDirectSum_apply]
  obtain ⟨t, _, he⟩ := g.property
  rw [← he, Germ.map_coe, ← Germ.coe_zero]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)

#print axioms Graded.zeroWeight_split_iff
#print axioms Graded.weightNear_split_iff
#print axioms Graded.weightSplitDirectSum
#print axioms Graded.weightSplitDirectSum_symm_rep
#print axioms Graded.weightSplitDirectSum_empty
end Positive.Active.Deng.Graded
end
