import PMGodement42
import PMClass42

/-!
# The linear Čech class map on a fixed open cover

Only the values of the cocycles on overlaps matter. The lifts themselves may be
chosen independently for each parameter; linearity holds after passing to `H 1`.
-/

noncomputable section
open OAI.NumberTheory.Transcendence TopologicalSpace
set_option autoImplicit false
namespace Positive.Godement42

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh.{0,0,0} R} {ι : Type} {F : Type} [AddCommGroup F] [Module ℂ F]

/-- Two systems with the same differences differ locally by a single global
raw primitive, hence determine the same class. -/
private theorem clLow_eq_of_same_diff (U : ι → Opens X) (cover : ∀ x, ∃ i, x ∈ U i)
    {z w : M.ab.D1} (hz : M.ab.δ1 z = 0) (hw : M.ab.δ1 w = 0)
    (t u : ι → M.Raw)
    (ht : ∀ i, ∀ x ∈ U i, M.ab.δ0 (t i) x = z x)
    (hu : ∀ i, ∀ x ∈ U i, M.ab.δ0 (u i) x = w x)
    (hd : ∀ i j x, x ∈ U i → x ∈ U j → t i x - t j x = u i x - u j x) :
    M.ab.clLow z = M.ab.clLow w := by
  obtain ⟨pick, hp⟩ := Classical.axiomOfChoice cover
  let v : M.Raw := fun x => t (pick x) x - u (pick x) x
  have hv : M.ab.δ0 v = z - w := by
    funext x
    obtain ⟨i, hi⟩ := cover x
    -- On U i the error is identically zero, not just zero at the point x.
    have h0 : M.RegAt x 0 := (regular_iff M 0 x).mpr (by rw [map_zero]; rfl)
    have he : M.RegAt x (v - (t i - u i)) := h0.congr <|
      (TopSite.eventually_mem hi).mono fun y hy => by
        change 0 = t (pick y) y - u (pick y) y - (t i y - u i y)
        rw [sub_sub_sub_comm, hd (pick y) i y (hp y) hy, sub_self]
    have h := (regular_iff M _ x).mp he
    rw [map_sub, Pi.sub_apply, sub_eq_zero, map_sub, Pi.sub_apply, ht i x hi, hu i x hi] at h
    exact h
  have hzw : M.ab.δ1 (z - w) = 0 := by rw [map_sub, hz, hw, sub_self]
  have hzero := (AbSh.clLow_eq_zero hzw).mpr ⟨v, hv⟩
  have h := AbSh.clLow_add hzw hw
  rw [sub_add_cancel, hzero, zero_add] at h
  exact h

/-- A family linear on overlaps defines a linear map to actual Godement
cohomology. Its value is computed by any system of lifts, and its kernel
consists exactly of differences of local regular sections. -/
theorem exists_class (α : ℂ →+* R.Sections) (U : ι → Opens X)
    (cover : ∀ x, ∃ i, x ∈ U i) (c : F → ι → ι → M.Raw)
    (reg : ∀ f i j x, x ∈ U i → x ∈ U j → M.RegAt x (c f i j))
    (tri : ∀ f i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      c f i j x + c f j k x = c f i k x)
    (add : ∀ f g i j x, x ∈ U i → x ∈ U j →
      c (f + g) i j x = c f i j x + c g i j x)
    (smul : ∀ (a : ℂ) f i j x, x ∈ U i → x ∈ U j →
      c (a • f) i j x = α a x () • c f i j x) :
    letI := M.scalar α
    ∃ q : F →ₗ[ℂ] M.H 1,
      (∀ f (z : M.ab.D1), M.ab.δ1 z = 0 → ∀ t : ι → M.Raw,
        (∀ i, ∀ x ∈ U i, M.ab.δ0 (t i) x = z x) →
        (∀ i j x, x ∈ U i → x ∈ U j → t i x - t j x = c f i j x) →
        q f = M.ab.clLow z) ∧
      (∀ f, q f = 0 ↔ ∃ s : ι → M.Raw,
        (∀ i, ∀ x ∈ U i, M.RegAt x (s i)) ∧
        (∀ i j x, x ∈ U i → x ∈ U j → s i x - s j x = c f i j x)) := by
  let _ := M.scalar α
  have lifts (f : F) := of_cocycle (M := M) U cover (c f) (reg f) (tri f)
  choose z hz lifts' using lifts
  choose t ht hd using lifts'
  have value (f : F) (w : M.ab.D1) (hw : M.ab.δ1 w = 0) (u : ι → M.Raw)
      (hu : ∀ i, ∀ x ∈ U i, M.ab.δ0 (u i) x = w x)
      (du : ∀ i j x, x ∈ U i → x ∈ U j → u i x - u j x = c f i j x) :
      M.ab.clLow (z f) = M.ab.clLow w :=
    clLow_eq_of_same_diff (M := M) U cover (hz f) hw (t f) u (ht f) hu
      fun i j x hi hj => (hd f i j x hi hj).trans (du i j x hi hj).symm
  let q : F →ₗ[ℂ] M.H 1 :=
    { toFun := fun f => M.ab.clLow (z f)
      map_add' := by
        intro f g
        have hsum : M.ab.δ1 (z f + z g) = 0 := by rw [map_add, hz f, hz g, add_zero]
        refine (value (f + g) (z f + z g) hsum (fun i => t f i + t g i) ?_ ?_).trans
          (AbSh.clLow_add (hz f) (hz g))
        · intro i x hi
          rw [map_add, Pi.add_apply, ht f i x hi, ht g i x hi, Pi.add_apply]
        · intro i j x hi hj
          rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, hd f i j x hi hj,
            hd g i j x hi hj, add f g i j x hi hj]
      map_smul' := by
        intro a f
        refine (value (a • f) _ (δ1_smul_eq_zero M α a (hz f))
          (fun i x => α a x () • t f i x) ?_ ?_).trans (clLow_smul M α a (hz f))
        · exact fun i x hi => δ0_smul_at M α a (ht f i x hi)
        · intro i j x hi hj
          rw [← smul_sub, hd f i j x hi hj, smul a f i j x hi hj] }
  refine ⟨q, value, ?_⟩
  intro f
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (AbSh.clLow_eq_zero (hz f)).mp h
    change M.Raw at v
    refine ⟨fun i => t f i - v, ?_, ?_⟩
    · intro i x hi
      rw [regular_iff, map_sub, hv, Pi.sub_apply, ht f i x hi, sub_self]
    · intro i j x hi hj
      exact (sub_sub_sub_cancel_right (t f i x) (t f j x) (v x)).trans (hd f i j x hi hj)
  · rintro ⟨s, hs, ds⟩
    have h0 : M.ab.δ1 0 = 0 := map_zero _
    refine (value f 0 h0 s ?_ ds).trans ((AbSh.clLow_eq_zero h0).mpr ⟨0, map_zero _⟩)
    exact fun i x hi => (regular_iff M _ x).mp (hs i x hi)

/-- A regular splitting on the smaller cover already kills the class on the
larger cover. Restrict the same raw lifts, not the chosen regular splitting. -/
theorem exists_nested_class (α : ℂ →+* R.Sections) (U : ι → Opens X)
    (cover : ∀ x, ∃ i, x ∈ U i) (c : F → ι → ι → M.Raw)
    (reg : ∀ f i j x, x ∈ U i → x ∈ U j → M.RegAt x (c f i j))
    (tri : ∀ f i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      c f i j x + c f j k x = c f i k x)
    (add : ∀ f g i j x, x ∈ U i → x ∈ U j →
      c (f + g) i j x = c f i j x + c g i j x)
    (smul : ∀ (a : ℂ) f i j x, x ∈ U i → x ∈ U j →
      c (a • f) i j x = α a x () • c f i j x)
    (V : ι → Opens X) (hle : ∀ i, V i ≤ U i) (covV : ∀ x, ∃ i, x ∈ V i) :
    letI := M.scalar α
    ∃ q : F →ₗ[ℂ] M.H 1,
      (∀ f (z : M.ab.D1), M.ab.δ1 z = 0 → ∀ t : ι → M.Raw,
        (∀ i, ∀ x ∈ U i, M.ab.δ0 (t i) x = z x) →
        (∀ i j x, x ∈ U i → x ∈ U j → t i x - t j x = c f i j x) →
        q f = M.ab.clLow z) ∧
      (∀ f, q f = 0 ↔ ∃ s : ι → M.Raw,
        (∀ i, ∀ x ∈ U i, M.RegAt x (s i)) ∧
        (∀ i j x, x ∈ U i → x ∈ U j → s i x - s j x = c f i j x)) ∧
      (∀ f, (∃ s : ι → M.Raw,
        (∀ i, ∀ x ∈ V i, M.RegAt x (s i)) ∧
        (∀ i j x, x ∈ V i → x ∈ V j → s i x - s j x = c f i j x)) → q f = 0) := by
  let _ := M.scalar α
  obtain ⟨q, hq, hker⟩ := exists_class (M := M) α U cover c reg tri add smul
  obtain ⟨qV, hqV, hkerV⟩ := exists_class (M := M) α V covV c
    (fun f i j x hi hj => reg f i j x (hle i hi) (hle j hj))
    (fun f i j k x hi hj hk => tri f i j k x (hle i hi) (hle j hj) (hle k hk))
    (fun f g i j x hi hj => add f g i j x (hle i hi) (hle j hj))
    (fun a f i j x hi hj => smul a f i j x (hle i hi) (hle j hj))
  have same (f : F) : q f = qV f := by
    obtain ⟨z, hz, t, ht, hd⟩ := of_cocycle (M := M) U cover (c f) (reg f) (tri f)
    exact (hq f z hz t ht hd).trans (hqV f z hz t
      (fun i x hi => ht i x (hle i hi))
      (fun i j x hi hj => hd i j x (hle i hi) (hle j hj))).symm
  exact ⟨q, hq, hker, fun f hs => (same f).trans ((hkerV f).mpr hs)⟩

end Positive.Godement42
