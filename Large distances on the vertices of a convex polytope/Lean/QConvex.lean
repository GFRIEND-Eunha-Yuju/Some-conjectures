import QBase

namespace ELV
open scoped RealInnerProductSpace

private theorem exposed {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {x : V} (hx : x ∈ s) (f : V →ₗ[ℝ] ℝ)
    (h : ∀ y ∈ s, f y < f x ∨ y = x) :
    x ∈ (convexHull ℝ s).extremePoints ℝ := by
  let t := {y | f y < f x ∨ y = x}
  have hc : Convex ℝ t := by
    intro y hy z hz a b ha hb hab
    rcases ha.eq_or_lt with ha|ha
    · subst a
      simpa [show b = 1 by linarith] using hz
    rcases hb.eq_or_lt with hb|hb
    · subst b
      simpa [show a = 1 by linarith] using hy
    have le : ∀ u ∈ t, f u ≤ f x := fun u hu => Or.elim hu le_of_lt (fun e => le_of_eq (congrArg f e))
    by_cases e : y = x ∧ z = x
    · right
      rw [e.1, e.2, ← add_smul, hab, one_smul]
    left
    simp only [map_add, map_smul, smul_eq_mul]
    rcases not_and_or.mp e with h₁ | h₂
    · linarith [mul_lt_mul_of_pos_left (Or.resolve_right hy h₁) ha, mul_le_mul_of_nonneg_left (le z hz) hb.le, congrArg (fun c : ℝ => c * f x) hab]
    · linarith [mul_lt_mul_of_pos_left (Or.resolve_right hz h₂) hb, mul_le_mul_of_nonneg_left (le y hy) ha.le, congrArg (fun c : ℝ => c * f x) hab]
  have sub : convexHull ℝ s ⊆ t := convexHull_min (fun y hy => h y hy) hc
  refine ⟨subset_convexHull ℝ s hx, ?_⟩
  rintro y hy z hz ⟨a,b,ha,hb,hab,e⟩
  rcases sub hy with h₁ | e'
  · have h₂ : f z ≤ f x := Or.elim (sub hz) le_of_lt (fun w => le_of_eq (congrArg f w))
    have ef := congrArg f e
    simp only [map_add, map_smul, smul_eq_mul] at ef
    linarith [mul_lt_mul_of_pos_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb.le, congrArg (fun c : ℝ => c * f x) hab]
  · exact e'

private theorem inner_or_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (h : ‖x‖ = ‖y‖) : ⟪x,y⟫ < ⟪x,x⟫ ∨ y = x := by
  by_cases he : y = x
  · exact .inr he
  left
  have ht := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he)))
  rw [norm_sub_sq_real, ← h] at ht
  rw [real_inner_self_eq_norm_sq]
  linarith

theorem join_convex {E F I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : I → E} {q : J → F} {r : ℝ}
    (hr : 0 < r) (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = r)
    (ap : affineSpan ℝ (Set.range p) = ⊤) (aq : affineSpan ℝ (Set.range q) = ⊤) :
    affineSpan ℝ (Set.range (joinPts p q)) = ⊤ ∧
    (convexHull ℝ (Set.range (joinPts p q))).extremePoints ℝ = Set.range (joinPts p q) := by
  constructor
  · let S := affineSpan ℝ (Set.range (joinPts p q))
    have left : ∀ u : E, WithLp.toLp 2 (u, (0 : F)) ∈ S := by
      intro u
      have hu : u ∈ affineSpan ℝ (Set.range p) := by rw [ap]; trivial
      refine affineSpan_induction (p := fun z => WithLp.toLp 2 (z,(0 : F)) ∈ S) hu ?_ ?_
      · intro u hu
        obtain ⟨i,rfl⟩ := hu
        exact subset_affineSpan ℝ _ ⟨Sum.inl i,rfl⟩
      · intro c u v w a b d
        convert S.smul_vsub_vadd_mem c a b d using 1
        apply (WithLp.ofLp_injective 2); apply Prod.ext <;> simp
    have right : ∀ v : F, WithLp.toLp 2 ((0 : E), v) ∈ S := by
      intro v
      have hv : v ∈ affineSpan ℝ (Set.range q) := by rw [aq]; trivial
      refine affineSpan_induction (p := fun z => WithLp.toLp 2 ((0 : E),z) ∈ S) hv ?_ ?_
      · intro v hv
        obtain ⟨i,rfl⟩ := hv
        exact subset_affineSpan ℝ _ ⟨Sum.inr i,rfl⟩
      · intro c u v w a b d
        convert S.smul_vsub_vadd_mem c a b d using 1
        apply (WithLp.ofLp_injective 2); apply Prod.ext <;> simp
    apply top_unique
    intro z _
    convert S.smul_vsub_vadd_mem 1 (left z.fst) (left 0) (right z.snd) using 1
    apply (WithLp.ofLp_injective 2); apply Prod.ext <;> simp
  · apply Set.Subset.antisymm extremePoints_convexHull_subset
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i =>
      let f : WithLp 2 (E × F) →ₗ[ℝ] ℝ :=
        { toFun := fun z => ⟪p i,z.fst⟫
          map_add' := by intros; simp [inner_add_right]
          map_smul' := by intros; simp [inner_smul_right] }
      apply exposed (Set.mem_range_self _) f
      rintro _ ⟨j,rfl⟩
      cases j with
      | inl j =>
        rcases inner_or_eq ((hp i).trans (hp j).symm) with h|h
        · exact Or.inl h
        · right; simp [joinPts,h]
      | inr j =>
        left
        change ⟪p i,0⟫ < ⟪p i,p i⟫
        simp [hp]
    | inr i =>
      let f : WithLp 2 (E × F) →ₗ[ℝ] ℝ :=
        { toFun := fun z => ⟪q i,z.snd⟫
          map_add' := by intros; simp [inner_add_right]
          map_smul' := by intros; simp [inner_smul_right] }
      apply exposed (Set.mem_range_self _) f
      rintro _ ⟨j,rfl⟩
      cases j with
      | inr j =>
        rcases inner_or_eq ((hq i).trans (hq j).symm) with h|h
        · exact Or.inl h
        · right; simp [joinPts,h]
      | inl j =>
        left
        change ⟪q i,0⟫ < ⟪q i,q i⟫
        rw [inner_zero_right, real_inner_self_eq_norm_sq,hq]
        positivity
end ELV



