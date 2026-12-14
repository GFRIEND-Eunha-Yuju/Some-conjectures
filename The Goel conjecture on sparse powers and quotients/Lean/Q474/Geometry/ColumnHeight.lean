import Q474.Geometry.DependentHeight
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Q474.Geometry
variable {F ι R S V W : Type} [Field F] {κ : ι → Type} [Fintype ι]

def columnTest (l : ℕ) (r : R → F) (s : S → F) (v : V → F) (w : W → F)
    (t : ∀ i, κ i → F) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∀ k b (a : ∀ i, κ i), ∃ i j,
    r i ^ l * v j = c * (s k ^ l * w b * ∏ h, t h (a h))

variable [NumberField F] [Fintype R] [Fintype S] [Fintype V] [Fintype W]
    [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]

theorem column_height {l : ℕ} {r : R → F} {s : S → F} {v : V → F} {w : W → F}
    {t : ∀ i, κ i → F} (hr : r ≠ 0) (hs : s ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (ht : ∀ i b, t i b ≠ 0) (test : columnTest l r s v w t) :
    ∑ i, projectiveHeight (t i) ≤
      (l : ℝ) * (projectiveHeight r - projectiveHeight s) +
        (projectiveHeight v - projectiveHeight w) := by
  obtain ⟨c,hc,h⟩ := test
  let x := fun j : S × W => s j.1 ^ l * w j.2
  let y := fun a : ∀ i, κ i => ∏ i, t i (a i)
  have hx : x ≠ 0 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hs
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hw
    exact fun e => mul_ne_zero (pow_ne_zero l hk) hb (congrFun e (k,b))
  have hy : y ≠ 0 := by
    intro e
    exact (Finset.prod_ne_zero_iff.mpr (fun j _ => ht j (Classical.arbitrary (κ j))))
      (congrFun e (fun j => Classical.arbitrary (κ j)))
  have bound : projectiveHeight (fun j : (S × W) × (∀ i, κ i) => x j.1 * y j.2) ≤
      projectiveHeight (fun j : R × V => r j.1 ^ l * v j.2) := by
    rw [← projectiveHeight_mul (Set.finite_range _) hc]
    apply projectiveHeight_mono (Set.finite_range _)
    rintro _ ⟨⟨⟨k,b⟩,a⟩,rfl⟩
    obtain ⟨i,j,he⟩ := h k b a
    exact ⟨(i,j),he⟩
  have hp : ∀ {A : Type} [Fintype A] (u : A → F), u ≠ 0 →
      projectiveHeight (fun i => u i ^ l) = (l : ℝ) * projectiveHeight u ∧
      (fun i => u i ^ l) ≠ 0 := by
    intro A _ u hu
    constructor
    · rw [projectiveHeight_eq (Set.finite_range _), projectiveHeight_eq (Set.finite_range _)]
      change Height.logHeight (u ^ l) / _ = _
      rw [Height.logHeight_pow, mul_div_assoc]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
      exact fun e => pow_ne_zero l hi (congrFun e i)
  rw [outer_height x y hx hy] at bound
  unfold x y at bound
  rw [dependent_height t ht, outer_height _ w (hp s hs).2 hw,
    outer_height _ v (hp r hr).2 hv, (hp s hs).1, (hp r hr).1] at bound
  linarith

end Q474.Geometry
