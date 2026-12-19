import TestSurface44

/-! Actual sections, curve decompositions and avoidance on a smooth surface. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
namespace Positive.Active.Deng.SatSingular.MovableDiv45
open Surface44
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] [IsIntegral X]
  {L : X.Line} {a : X.Raw} {E : Set X}

include π in
/-- A zero of a nonzero regular section lies on an integral test curve in its
zero locus. The maximal points of a Cartier support have coheight one. -/
theorem curve_through_zero (hd : topologicalKrullDim X = 2) (ha : L.Reg a)
    (hn : a ≠ 0) {x : X} (hx : ¬ IsUnit (a x)) :
    ∃ t : Numerical.Test X, x ∈ Set.range t.i ∧
      Set.range t.i ⊆ {z | ¬ IsUnit (a z)} ∧ t.i.rawMap a = 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨I,hI⟩ := exists_ideal_line ha
  have hc : Cuts I L a := ⟨ha,hI⟩
  have hcar := hc.isCartier (fun y ↦ mem_nonZeroDivisors_of_ne_zero ((reg_ne_zero_iff ha y).mp hn))
  have hxi : x ∈ I.support := not_not.mp (mt hc.isUnit_iff.mpr hx)
  obtain ⟨y,hxy,hy⟩ := exists_maximal_ge hxi
  have he := π.height_add_coheight_of_irreducible y
  rw [hd,hcar.coheight hy] at he
  have h2 : Order.height y + 1 = 1 + 1 :=
    (show Order.height y + 1 = 2 from WithBot.coe_eq_coe.mp he).trans (by norm_num)
  have hh : Order.height y = 1 := by
    exact le_antisymm ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h2.le)
      ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h2.ge)
  let J := vanishingIdeal (Closeds.closure {y})
  let i := J.subschemeι
  have hi (z : X) : z ∈ Set.range i ↔ z ≤ y := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.symm
  obtain ⟨η,hη⟩ := (hi y).mpr le_rfl
  have hdim : topologicalKrullDim J.subscheme = 1 := by
    rw [Scheme.dim_eq_height (x := η), ← i.height_of_isClosedImmersion, hη, hh, WithBot.coe_one]
    intro w
    rw [← i.le_iff_of_isPreimmersion, hη]
    exact (hi _).mp (Set.mem_range_self _)
  have hsub : Set.range i ⊆ {z | ¬ IsUnit (a z)} := by
    intro z hz hu
    exact (hc.isUnit_iff.mp hu) ((show y ⤳ z from (hi z).mp hz).mem_closed I.support.isClosed hy.1)
  refine ⟨⟨J.subscheme,inferInstance,hdim,i,inferInstance⟩,(hi x).mpr hxy,hsub,?_⟩
  change i.rawMap a = 0
  by_contra h
  have hu := gen_unit_of_ne (ha.pull i) h
  exact hsub (Set.mem_range_self (genericPoint J.subscheme))
    (isUnit_of_map_unit (i.mapOs _) _ hu)

include π in
/-- Induction by actual section division. The outer order shrinks a closed
bound on the support. At a chosen point of that bound we can first divide
as long as necessary by strict divisibility in the noetherian local ring. -/
theorem section_induction [Smooth π] (hd : topologicalKrullDim X = 2)
    (P : X.Line → X.Raw → Prop)
    (base : ∀ (M : X.Line) (b : X.Raw), M.Reg b → (∀ z, IsUnit (b z)) → P M b)
    (step : ∀ (M : X.Line) (b : X.Raw) (t : Numerical.Test X) (B : X.Line) (s : X.Raw),
      M.Reg b → Cut t.i B s → P M b → P (B * M) (s * b))
    (ha : L.Reg a) (hn : a ≠ 0) : P L a := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  suffices h : ∀ Z : Closeds X, ∀ (M : X.Line) (b : X.Raw), M.Reg b → b ≠ 0 →
      {z | ¬ IsUnit (b z)} ⊆ (Z : Set X) → P M b from h ⊤ L a ha hn (Set.subset_univ _)
  intro Z
  induction Z using (wellFounded_lt (α := Closeds X)).induction with
  | h Z ih =>
    intro M b hb hne hsub
    by_cases hu : ∀ z, IsUnit (b z)
    · exact base M b hb hu
    obtain ⟨x,hx⟩ := not_forall.mp hu
    have hxZ := hsub hx
    by_contra hbad
    let T := {r : X.Os x | ∃ (N : X.Line) (c : X.Raw), N.Reg c ∧ c ≠ 0 ∧
      {z | ¬ IsUnit (c z)} ⊆ (Z : Set X) ∧ c x = r ∧ ¬ P N c}
    obtain ⟨_,⟨N,c,hc,hcn,hs,rfl,hfail⟩,hmin⟩ := wellFounded_dvdNotUnit.has_min T
      ⟨b x,M,b,hb,hne,hsub,rfl,hbad⟩
    apply hfail
    by_cases hcx : IsUnit (c x)
    · let W : Closeds X := ⟨(Z : Set X) \ X.unitOpen c, Z.isClosed.sdiff (X.unitOpen c).isOpen⟩
      have hlt : W < Z := lt_of_le_not_ge (fun _ h ↦ h.1) (fun h ↦
        (h hxZ).2 (hc.mem_unitOpen.mpr hcx))
      exact ih W hlt N c hc hcn (fun _ h ↦ ⟨hs h,mt hc.mem_unitOpen.mp h⟩)
    obtain ⟨t,ht,_,hz⟩ := curve_through_zero π hd hc hcn hcx
    have := t.closed
    obtain ⟨B,s,hcut⟩ := cut_of_cartier (t := t) (surface_cartier π hd t)
    obtain ⟨d,hd',he⟩ := divide_section hcut hc hz
    have he' : c x = d x * s x := (congrFun he x).trans (mul_comm _ _)
    have hdn : d x ≠ 0 := left_ne_zero_of_mul (by rw [← he']; exact (reg_ne_zero_iff hc x).mp hcn)
    have hds : {z | ¬ IsUnit (d z)} ⊆ (Z : Set X) := by
      intro z h
      apply hs
      intro hunit
      rw [he,Pi.mul_apply] at hunit
      exact h (IsUnit.mul_iff.mp hunit).2
    have hp : P (N / B) d := by
      by_contra h
      exact hmin (d x) ⟨_,d,hd',(reg_ne_zero_iff hd' x).mpr hdn,hds,rfl,h⟩
        ⟨hdn,s x,fun u ↦ (hcut.unit_iff x).mp u ht,he'⟩
    simpa only [mul_div_cancel,← he] using step _ _ t B s hd' hcut hp

omit [IsIntegral X] [IsProjective π] in
include π in
/-- Simultaneous avoidance over the infinite ground field. -/
theorem avoid_finite (hg : L.GloballyGenerated) {T : Set X} (ht : T.Finite) :
    ∃ b : X.Raw, L.Reg b ∧ ∀ y ∈ T, IsUnit (b y) := by
  let := ht.fintype
  choose v hv he using fun y : T ↦ hg y
  have h : ∀ᶠ c in generalCoefficients (↥T) ℂ, ∀ y : T,
      IsUnit ((0 + ∑ i, π.spCoord (c i) * v i) y) :=
    eventually_all.mpr fun y ↦ π.eventually_isUnit_sum 0 ⟨y, he y⟩
  obtain ⟨c,hc⟩ := h.exists
  simp only [zero_add] at hc
  exact ⟨∑ y, π.spCoord (c y) * v y, LineBundle.reg_sum (fun i _ x ↦
    (hv i x).left_mul' (π.regAt_spCoord _ x)), fun y hy ↦ hc ⟨y,hy⟩⟩

include π in
/-- Factor the line *and the given section*. Repetitions in the list keep
multiplicities. The union of the listed curves is exactly the nonunit locus. -/
theorem section_factorization [Smooth π] (hd : topologicalKrullDim X = 2)
    (ha : L.Reg a) (hn : a ≠ 0) :
    ∃ (l : List ((Numerical.Test X × X.Line) × X.Raw)) (M : X.Line) (b : X.Raw),
      L = (l.map (fun p ↦ p.1.2)).prod * M ∧ a = (l.map Prod.snd).prod * b ∧
      M.Reg b ∧ (∀ x, IsUnit (b x)) ∧ (∀ p ∈ l, Cut p.1.1.i p.1.2 p.2) ∧
      ∀ x, ¬ IsUnit (a x) ↔ ∃ p ∈ l, x ∈ Set.range p.1.1.i := by
  refine section_induction π hd (fun L a ↦
    ∃ (l : List ((Numerical.Test X × X.Line) × X.Raw)) (M : X.Line) (b : X.Raw),
      L = (l.map (fun p ↦ p.1.2)).prod * M ∧ a = (l.map Prod.snd).prod * b ∧
      M.Reg b ∧ (∀ x, IsUnit (b x)) ∧ (∀ p ∈ l, Cut p.1.1.i p.1.2 p.2) ∧
      ∀ x, ¬ IsUnit (a x) ↔ ∃ p ∈ l, x ∈ Set.range p.1.1.i) ?_ ?_ ha hn
  · intro M b hb hu
    exact ⟨[],M,b,by simp,by simp,hb,hu,by simp,by simp [hu]⟩
  · rintro N c t B s _ hc ⟨l,M,b,he,he',hb,hu,hcuts,hz⟩
    have := t.closed
    refine ⟨((t,B),s) :: l,M,b,?_,?_,hb,hu,?_,?_⟩
    · simp only [List.map_cons,List.prod_cons,mul_assoc,← he]
    · simp only [List.map_cons,List.prod_cons,mul_assoc,← he']
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hc
      · exact hcuts _ hp
    · intro x
      rw [Pi.mul_apply, IsUnit.mul_iff, hc.unit_iff, not_and_or, not_not, hz]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

include π in
/-- Pair-list interface for a prescribed nonzero regular section. -/
theorem section_decomposition [Smooth π] (hd : topologicalKrullDim X = 2)
    (ha : L.Reg a) (hn : a ≠ 0) :
    ∃ (l : List (Numerical.Test X × X.Line)) (M : X.Line) (b : X.Raw),
      L = (l.map Prod.snd).prod * M ∧ M.Reg b ∧ (∀ x, IsUnit (b x)) ∧
      ∀ p ∈ l, (∃ s, Cut p.1.i p.2 s) ∧ Set.range p.1.i ⊆ {x | ¬ IsUnit (a x)} := by
  obtain ⟨l,M,b,he,_,hb,hu,hc,hz⟩ := section_factorization π hd ha hn
  refine ⟨l.map Prod.fst,M,b,by rw [List.map_map]; exact he,hb,hu,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact ⟨⟨q.2,hc q hq⟩,fun x hx ↦ (hz x).mpr ⟨q,hq,hx⟩⟩

include π in
/-- A generated line admits a nonzero section whose divisor contains no
integral curve lying inside the fixed proper closed set `E`. -/
theorem avoid_curves [Smooth π] (hd : topologicalKrullDim X = 2)
    (hE : IsClosed E) (hne : Eᶜ.Nonempty) (hg : L.GloballyGenerated) :
    ∃ a : X.Raw, L.Reg a ∧ a ≠ 0 ∧ ∀ t : Numerical.Test X,
      Set.range t.i ⊆ {x | ¬ IsUnit (a x)} → ¬ Set.range t.i ⊆ E := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨S,hS,hcl,hir,hcov⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hE
  have := hS.to_subtype
  let g (W : S) := (hir _ W.property).genericPoint
  have gen (W : S) : IsGenericPoint (g W) W.val :=
    (hir _ W.property).isGenericPoint_genericPoint (hcl _ W.property)
  obtain ⟨a,ha,hu⟩ := avoid_finite π hg ((Set.finite_range g).insert (genericPoint X))
  refine ⟨a,ha,fun e ↦ (hu _ (Set.mem_insert _ _)).ne_zero (congrFun e _),?_⟩
  intro t hz ht
  have := t.closed
  have := t.integral
  let u := t.i (genericPoint t.C)
  have hc : Order.coheight u = 1 := by
    unfold u
    rw [t.i.coheight_of_cartier (surface_cartier π hd t),
      Order.coheight_eq_zero.mpr (show IsMax (genericPoint t.C) from
        fun z _ ↦ (genericPoint_spec t.C).specializes trivial), zero_add]
  have huE : u ∈ E := ht (Set.mem_range_self _)
  rw [hcov] at huE
  obtain ⟨W,hW,hw⟩ := huE
  let w : S := ⟨W,hW⟩
  have hlt : u < g w := by
    refine lt_of_le_not_ge ((gen w).specializes hw) ?_
    intro h
    have hunit := hu (g w) (Set.mem_insert_of_mem _ (Set.mem_range_self w))
    exact hz (Set.mem_range_self _) (ha.mem_unitOpen.mp
      ((show u ⤳ g w from h).mem_open (X.unitOpen a).isOpen (ha.mem_unitOpen.mpr hunit)))
  have hle := Order.coheight_add_one_le hlt
  rw [hc] at hle
  have hmax : IsMax (g w) := by
    rw [← Order.coheight_eq_zero, ← nonpos_iff_eq_zero]
    exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp (by simpa using hle)
  have hyE : g w ∈ E := by rw [hcov]; exact ⟨_,hW,(gen w).mem⟩
  obtain ⟨x,hx⟩ := hne
  have hxy : x ≤ g w := (show x ≤ genericPoint X from (genericPoint_spec X).specializes trivial).trans
    (hmax (show g w ≤ genericPoint X from (genericPoint_spec X).specializes trivial))
  exact hx ((show g w ⤳ x from hxy).mem_closed hE hyE)

end Positive.Active.Deng.SatSingular.MovableDiv45
end
