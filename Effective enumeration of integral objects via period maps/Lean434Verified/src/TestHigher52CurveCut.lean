import TestHigher52AvoidCut

/-! Signs on integral test curves that meet a fixed open set control arbitrary
mixed cuts by generated lines. On a disconnected section we use all components. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Scheme.{0}} {π : X ⟶ Sp ℂ} {d : ℕ} {S : X.Line} {E : Set X}

theorem cutInt_split [Nonempty X] [Nonempty Y] [Nonempty Z] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π d) (j : Y ⟶ X) [IsClosedImmersion j] [IsOpenImmersion j]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsOpenImmersion i] (hc : Set.range i = (Set.range j)ᶜ)
    {ls : List X.Line} (hl : ls.length = d) :
    cutInt π ls = cutInt (j ≫ π) (ls.map j.lineMap) + cutInt (i ≫ π) (ls.map i.lineMap) := by
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.of_isClosedImmersion i
  have split (l : List X.Line) (M : X.Line) : hdDiff π l M =
      hdDiff (j ≫ π) (l.map j.lineMap) (j.lineMap M) +
      hdDiff (i ≫ π) (l.map i.lineMap) (i.lineMap M) := by
    induction l generalizing M with
    | nil => exact hd_split π j i hc M
    | cons L l ih =>
      rw [hdDiff,ih,ih,List.map_cons,List.map_cons,map_div,map_div,hdDiff,hdDiff]
      omega
  refine (cutInt_spec hp hl).unique (fun T ht M ↦ ?_)
  have hy := cutInt_spec (hp.pull j) (ls := ls.map j.lineMap) (by rwa [List.length_map])
  have hz := cutInt_spec (hp.pull i) (ls := ls.map i.lineMap) (by rwa [List.length_map])
  filter_upwards [hy _ (ht.pull_immersion j) (j.lineMap M),
    hz _ (ht.pull_immersion i) (i.lineMap M)] with t h k
  rw [split,map_mul,map_mul,map_zpow,map_zpow,h,k]

theorem cutInt_curve [IsIntegral X] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π 1) (S : X.Line) : cutInt π [S] = degree S := by
  obtain ⟨T,ht⟩ := IsProjective.exists_isVeryAmple π
  have hd : topologicalKrullDim X = 1 := by simpa using hp.dim
  refine (mixedCut_leading (d := 0) hp ht S).unique ?_
  rw [Leading]
  filter_upwards [eventually_degree π hd ht S⁻¹ S] with t ht'
  rwa [← div_eq_mul_inv,div_mul_cancel] at ht'

private def Outside (E : Set X) (S : X.Line) : Prop :=
  ∀ t : Numerical.Test X, ¬ Set.range t.i ⊆ E → degree (t.i.lineMap S) ≤ 0

private theorem Outside.restrict (h : Outside E S) (i : Y ⟶ X) [IsClosedImmersion i] :
    Outside (i ⁻¹' E) (i.lineMap S) := by
  intro t ht
  have := t.closed
  have h' := h ⟨t.C,t.integral,t.dim,t.i ≫ i,inferInstance⟩ (by
    intro hin; apply ht; rintro _ ⟨x,rfl⟩; exact hin ⟨x,rfl⟩)
  simpa only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] using h'

private def OnCuts (d : ℕ) (X : Scheme.{0}) : Prop :=
  ∀ (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π], Numerical.Pure π (d+1) →
    ∀ (E : Set X), IsClosed E → (∀ x ∈ E, Order.height x < (d+1 : ℕ)) →
    ∀ S : X.Line, Outside E S → ∀ xs : List X.Line, xs.length = d →
    (∀ A ∈ xs, A.IsVeryAmple π) → cutInt π (xs++[S]) ≤ 0

private theorem onCuts_split [Nonempty X] [NoetherianSpace X]
    (h : ∀ (T : Scheme.{0}) [ConnectedSpace T], OnCuts d T) : OnCuts d X := by
  refine clopen_induction (OnCuts d) h ?_
  intro T Y Z _ _ _ j _ _ i _ _ hc hy hz ρ _ _ hp E hE he S hs xs hx ha
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.of_isClosedImmersion i
  rw [cutInt_split hp j i hc (by simp [hx])]
  simp only [List.map_append,List.map_cons,List.map_nil]
  apply add_nonpos
  · refine hy _ (hp.pull j) _ (hE.preimage j.continuous) (fun x hx ↦ ?_)
      _ (hs.restrict j) _ (by rwa [List.length_map]) ?_
    · rw [← j.height_of_isClosedImmersion]; exact he _ hx
    · intro B hb; obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hb; exact (ha A hA).pull_immersion j
  · refine hz _ (hp.pull i) _ (hE.preimage i.continuous) (fun x hx ↦ ?_)
      _ (hs.restrict i) _ (by rwa [List.length_map]) ?_
    · rw [← i.height_of_isClosedImmersion]; exact he _ hx
    · intro B hb; obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hb; exact (ha A hA).pull_immersion i

private theorem onCuts (d : ℕ) (X : Scheme.{0}) [Nonempty X] : OnCuts d X := by
  induction d generalizing X with
  | zero =>
    intro π _ _
    have := IsProjective.isProper π
    have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
    refine onCuts_split (d := 0) ?_ π
    intro T _ ρ _ _ hp E hE he S hs xs hx ha
    have := ρ.isIntegral_of_smooth
    have hd : topologicalKrullDim T = 1 := by simpa using hp.dim
    have ho : ¬ Set.range (𝟙 T : T ⟶ T) ⊆ E := by
      intro hin
      have hgt := he (genericPoint T) (hin ⟨genericPoint T,rfl⟩)
      have hg : Order.height (genericPoint T) = 1 :=
        WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint T)
          (fun y ↦ genericPoint_specializes y)).symm.trans hd)
      simp [hg] at hgt
    rw [List.length_eq_zero_iff.mp hx,List.nil_append,cutInt_curve hp]
    simpa only [Scheme.Hom.id_lineMap,MonoidHom.id_apply] using
      hs ⟨T,inferInstance,hd,𝟙 T,inferInstance⟩ ho
  | succ d ih =>
    intro π _ _
    have := IsProjective.isProper π
    have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
    refine onCuts_split (d := d+1) ?_ π
    intro T _ ρ _ _ hp E hE he S hs xs hx ha
    have := ρ.isIntegral_of_smooth
    cases xs with
    | nil => simp at hx
    | cons A xs =>
      have hy : xs.length = d := Nat.succ.inj hx
      obtain ⟨Y,_,j,_,_,_,hp',s,hc,he'⟩ := hyperplane_drop (ha A (by simp)) hp hE he
      rw [List.cons_append,cutInt_restrict hp (by simp [hy]) hp' hc,List.map_append,
        List.map_cons,List.map_nil]
      refine ih Y _ hp' _ (hE.preimage j.continuous) he' _ (hs.restrict j) _
        (by rwa [List.length_map]) ?_
      intro B hb
      obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hb
      exact (ha L (List.mem_cons_of_mem _ hL)).pull_immersion j

/-- The test curve only has to meet `Eᶜ`. No condition on degrees inside `E`.
The `d` generated factors may all be different. -/
theorem cutInt_nonpos_of_tests [IsIntegral X] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π (d+1)) {xs : List X.Line} (hx : xs.length = d)
    (ha : ∀ A ∈ xs, A.GloballyGenerated) (hE : IsClosed E) (ho : Eᶜ.Nonempty)
    (hs : ∀ t : Numerical.Test X, ¬ Set.range t.i ⊆ E → degree (t.i.lineMap S) ≤ 0) :
    cutInt π (xs++[S]) ≤ 0 := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨T,ht⟩ := IsProjective.exists_isVeryAmple π
  have he := height_lt_of_proper hp hE ho
  have h := leading_perturb hp T xs [S] (by simp [hx])
  by_contra! hpos
  obtain ⟨k,hk,hv⟩ := ((eventually_ge_atTop 0).and (h.eventually_pos
    (mul_pos (by exact_mod_cast Nat.factorial_pos _) hpos))).exists
  refine hv.not_ge (onCuts d X π hp E hE he S hs _ (by rwa [List.length_map]) ?_)
  intro B hb
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hb
  rw [← Int.toNat_of_nonneg hk,zpow_natCast]
  exact ht.mul_globallyGenerated ((ha A hA).pow _)

#print axioms cutInt_split
#print axioms cutInt_curve
#print axioms cutInt_nonpos_of_tests
end Positive.Active.Deng.Higher52
end
