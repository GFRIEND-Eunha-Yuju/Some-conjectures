import TestTop60AdjRegular

/-! The closed adjunction map is regular, and realizes the tensor pullback.
Everything is over the original base, with no projective compactification. -/
noncomputable section
namespace Q478.Top60.Adj
open AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence Filter Topology
open AlgebraicGeometry.Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6000

variable {X Z S : Scheme.{0}} (π : X ⟶ S) (i : Z ⟶ X)
    {ι I : Type} [Fintype I] {D : ι → X.IdealSheafData} {j : I → ι} {d n : ℕ}
    {L : X.Line} {a : X.Raw}

/-- To prove regularity of a semilinear family it suffices to check the
image of one regular generator at each point, on a neighbourhood there. -/
lemma good_of_generator {M : ModSh.{0,0,0} X.𝒪} {N : ModSh.{0,0,0} Z.𝒪}
    (R : ∀ z : Z, M (i z) →ₛₗ[i.mapOs z] N z)
    (h : ∀ z : Z, ∃ (s : M.Raw) (t : N.Raw), M.RegAt (i z) s ∧ N.RegAt z t ∧
      Surjective (fun b : X.Os (i z) ↦ b • s (i z)) ∧ ∀ᶠ y in 𝓝 z, R y (s (i y)) = t y) :
    ((TopSite.map i.cts).pullSheets M.sheets).Map N.sheets (fun z ↦ R z) := by
  apply Sheets.map_pull_iff.mpr
  intro z v hv
  obtain ⟨s,t,hs,ht,hgen,he⟩ := h z
  obtain ⟨b,hb⟩ := hgen (v (i z))
  obtain ⟨u,hu,eu⟩ := X.𝒪.exists_regAt (x := i z) b
  have eq : ∀ᶠ x in 𝓝 (i z), u x • s x = v x :=
    (hu.smul hs).eventuallyEq hv (by change u (i z) • s (i z) = _; rw [eu]; exact hb)
  apply ((i.map𝒪.regAt (x := z) hu).smul ht).congr
  filter_upwards [he, (i.cts.continuous.tendsto z).eventually eq] with y hy ey
  change i.mapOs y (u (i y)) • t y = R y (v (i y))
  rw [← show u (i y) • s (i y) = v (i y) from ey, map_smulₛₗ, hy]

variable [IsClosedImmersion i]

/-- A unique algebraic adjunction morphism with the stated normalization,
independent of equations and coordinates. Its stalks exhibit base change. -/
theorem adjunction_map (h : π.SNC D) (hj : Injective j) (hk : i.ker = ⨆ k, D (j k))
    (hd : ∀ z, π.rdim (i z) = d) (e : (I ⊕ Fin n) ≃ Fin d)
    (ha : L.Reg a) (he : ∀ x, (∏ k, D (j k)).stalk x = Ideal.span {a x}) :
    ∃! R : ModSh.Map i.map𝒪 ((forms π d).twist L) (forms (i ≫ π) n), R.IsBC ∧
      ∀ z : Z, Formula ((fam π).diff.stalk (i z)) ((fam (i ≫ π)).diff.stalk z) (i.mapOs z) e
        (fun k ↦ (D (j k)).stalk (i z)) (a (i z)) (R z) := by
  have hs := fun z ↦ snc_stalk π i h hj hk z (hd z) e (he (i z))
  choose R hR using fun z ↦ (hs z).exists
  have hg : ((TopSite.map i.cts).pullSheets ((forms π d).twist L).sheets).Map
      (forms (i ≫ π) n).sheets (fun z ↦ R z) := by
    apply good_of_generator i (M := (forms π d).twist L) (N := forms (i ≫ π) n) R
    intro z
    obtain ⟨t,s,r,hr,gen,ht,htr⟩ := local_generator π i h hj hk e ha he z (hd z)
    refine ⟨r • symbols π e t s,tangents π i s,hr,ht,gen.surjective,?_⟩
    filter_upwards [(i.cts.continuous.tendsto z).eventually htr] with y hy
    exact (hR y).2 (fun k ↦ t k (i y)) hy.1 (r (i y)) hy.2 (fun k ↦ s k (i y))
  refine ⟨⟨R,hg⟩, ⟨fun z ↦ (hR z).1,fun z ↦ (hR z).2⟩, ?_⟩
  rintro R' ⟨hb,hf⟩
  exact ModSh.Map.ext (funext fun z ↦ (hs z).unique ⟨hb z,hf z⟩ (hR z))

/-- Closed adjunction for any given line and regular section representing
the product ideal. The target is the ordinary differential top piece on Z. -/
theorem adjunction (h : π.SNC D) (hj : Injective j) (hk : i.ker = ⨆ k, D (j k))
    (hd : ∀ z, π.rdim (i z) = d) (ha : L.Reg a)
    (he : ∀ x, (∏ k, D (j k)).stalk x = Ideal.span {a x}) :
    Nonempty ((i.map𝒪.pullMod ((forms π d).twist L)).Equiv (forms (i ≫ π) (d - Nat.card I))) := by
  classical
  by_cases hz : Nonempty Z
  · obtain ⟨z⟩ := hz
    have hr := (h.sncAt (i z)).rdim_stratum_range hj hk
    let e : (I ⊕ Fin (d - Nat.card I)) ≃ Fin d := Finite.equivFinOfCardEq (by
      rw [Nat.card_sum, Nat.card_fin]; have := hd z; omega)
    obtain ⟨R,⟨bc,_⟩,_⟩ := adjunction_map π i h hj hk hd e ha he
    exact ⟨(i.map𝒪.isBC_unitMod _).liftEquiv bc⟩
  · have : IsEmpty Z := not_nonempty_iff.mp hz
    exact ⟨ModSh.Equiv.ofBijective 0 (fun z ↦ isEmptyElim (z : Z))⟩

/-- No line-bundle hypothesis: construct the effective Cartier line of
the selected components and identify the restriction of the adjoint. -/
theorem exists_adjunction (h : π.SNC D) (hj : Injective j) (hk : i.ker = ⨆ k, D (j k))
    (hd : ∀ z, π.rdim (i z) = d) :
    ∃ (L : X.Line) (a : X.Raw), L.Reg a ∧ (∀ x, (∏ k, D (j k)).stalk x = Ideal.span {a x}) ∧
      Nonempty ((i.map𝒪.pullMod ((forms π d).twist L)).Equiv (forms (i ≫ π) (d - Nat.card I))) := by
  have cart : (∏ k, D (j k)).IsCartier := isCartier_prod fun k _ ↦ h.isCartier (j k)
  obtain ⟨L,a,ha,he⟩ := cart.exists_line
  exact ⟨L,a,ha,he,adjunction π i h hj hk hd ha he⟩

end Q478.Top60.Adj
