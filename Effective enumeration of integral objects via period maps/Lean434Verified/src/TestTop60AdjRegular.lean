import TestTop60AdjChart

/-! Regular local frames for the numerator and denominator of adjunction. -/
noncomputable section
namespace Q478.Top60.Adj
open AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence Filter Topology
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 5000

variable {X Z S : Scheme.{0}} (π : X ⟶ S) (i : Z ⟶ X)
    {ι I : Type} {D : ι → X.IdealSheafData} {j : I → ι} {d n : ℕ}
    {L : X.Line} {a : X.Raw}

def symbols (e : (I ⊕ Fin n) ≃ Fin d) (t : I → X.Raw) (s : Fin n → X.Raw) :
    (forms π d).Raw := fun x ↦ symbol ((fam π).diff.stalk x) e (fun k ↦ t k x) (fun k ↦ s k x)

def tangents (s : Fin n → X.Raw) : (forms (i ≫ π) n).Raw :=
  fun z ↦ tangent ((fam (i ≫ π)).diff.stalk z) (i.mapOs z) (fun k ↦ s k (i z))

lemma symbols_reg (e : (I ⊕ Fin n) ≃ Fin d) {x : X} {t : I → X.Raw} {s : Fin n → X.Raw}
    (ht : ∀ k, X.RegAt x (t k)) (hs : ∀ k, X.RegAt x (s k)) :
    (forms π d).RegAt x (symbols π e t s) := by
  refine ((fam π).diff.wedge d).regAt
    (v := fun k y ↦ Sum.elim (fun j ↦ ((fam π).diff.stalk y).dx (t j y))
      (fun l ↦ ((fam π).diff.stalk y).dx (s l y)) (e.symm k)) ?_
  intro k
  cases e.symm k with
  | inl j => exact (fam π).diff.map_dx.regAt (ht j).to𝒪
  | inr l => exact (fam π).diff.map_dx.regAt (hs l).to𝒪

lemma tangents_reg {z : Z} {s : Fin n → X.Raw} (hs : ∀ k, X.RegAt (i z) (s k)) :
    (forms (i ≫ π) n).RegAt z (tangents π i s) := by
  exact ((fam (i ≫ π)).diff.wedge n).regAt
    (v := fun k y ↦ ((fam (i ≫ π)).diff.stalk y).dx (i.mapOs y (s k (i y))))
    (fun k ↦ (fam (i ≫ π)).diff.map_dx.regAt (i.map𝒪.regAt (x := z) (hs k).to𝒪))

variable [Fintype I]

/-- The quotient of the Cartier section by the product of local equations
is a regular frame of the *given* line, not just a stalkwise unit. -/
lemma local_equations (h : π.SNC D) (ha : L.Reg a)
    (he : ∀ x, (∏ k, D (j k)).stalk x = Ideal.span {a x}) (x : X) :
    ∃ (t : I → X.Raw) (r : X.Raw), (∀ k, X.RegAt x (t k)) ∧ L.RegAt x r ∧ IsUnit (r x) ∧
      ∀ᶠ y in 𝓝 x, (∀ k, (D (j k)).stalk y = Ideal.span {t k y}) ∧ r y * ∏ k, t k y = a y := by
  choose t ht ht' using fun k ↦ (h.isCartier (j k)).exists_span x
  let T : X.Raw := ∏ k, t k
  have hT (y : X) : T y = ∏ k, t k y := by simp [T, Finset.prod_apply]
  have hrT : (1 : X.Line).RegAt x T := by
    simpa only [Finset.prod_const_one] using
      (LineBundle.regAt_prod (I := Finset.univ) (N := fun _ : I ↦ (1 : X.Line))
        (f := t) (fun k _ ↦ (ht k).line))
  have good : ∀ᶠ y in 𝓝 x, (∀ k, (D (j k)).stalk y = Ideal.span {t k y}) ∧
      T y ∈ (X.Os y)⁰ ∧ ∃ u, IsUnit u ∧ u * T y = a y := by
    filter_upwards [Filter.eventually_all.mpr ht'] with y hy
    have hj := fun k ↦ (hy k).1
    have hn : T y ∈ (X.Os y)⁰ := hT y ▸ prod_mem fun k _ ↦ (hy k).2
    exact ⟨hj,hn,exists_unit_of_span_eq hn (by rw [hT, ← product_span hj, he])⟩
  have ex (y : X) : ∃ u, IsUnit u ∧ ((∃ v, IsUnit v ∧ v * T y = a y) → u * T y = a y) := by
    by_cases h' : ∃ v, IsUnit v ∧ v * T y = a y
    · obtain ⟨v,hv,ev⟩ := h'
      exact ⟨v,hv,fun _ ↦ ev⟩
    · exact ⟨1,isUnit_one,fun hv ↦ (h' hv).elim⟩
  choose r hr er using ex
  refine ⟨t,r,ht,?_,hr x,good.mono fun y hy ↦ ⟨hy.1, (hT y) ▸ er y hy.2.2⟩⟩
  apply hrT.div (good.mono fun _ hy ↦ hy.2.1)
  rw [one_mul]
  apply (ha x).congr
  filter_upwards [good] with y hy
  exact (er y hy.2.2).symm.trans (mul_comm _ _)

/-- A section generating at the point, with the normalized expression valid
in a whole neighbourhood. Chart openness is not needed for this step. -/
theorem local_generator [IsClosedImmersion i] (h : π.SNC D) (hj : Injective j)
    (hk : i.ker = ⨆ k, D (j k)) (e : (I ⊕ Fin n) ≃ Fin d)
    (ha : L.Reg a) (he : ∀ x, (∏ k, D (j k)).stalk x = Ideal.span {a x})
    (z : Z) (hd : π.rdim (i z) = d) :
    ∃ (t : I → X.Raw) (s : Fin n → X.Raw) (r : X.Raw),
      ((forms π d).twist L).RegAt (i z) (r • symbols π e t s) ∧
      Bijective (fun b : X.Os (i z) ↦ b • r (i z) • symbols π e t s (i z)) ∧
      (forms (i ≫ π) n).RegAt z (tangents π i s) ∧
      ∀ᶠ y in 𝓝 (i z), (∀ k, (D (j k)).stalk y = Ideal.span {t k y}) ∧
        r y * ∏ k, t k y = a y := by
  obtain ⟨t,r,ht,hr,hu,htr⟩ := local_equations π h ha he (i z)
  have ct : π.Coord (i z) (fun k ↦ t k (i z)) := by
    apply (h.sncAt _).coord_of_span hj (image_support i hk z)
    rw [stalk_iSup, Ideal.span_range_eq_iSup]
    exact iSup_congr htr.self_of_nhds.1
  have hn : d = n + Nat.card I := by
    simpa only [Nat.card_sum, Nat.card_fin, add_comm n] using (Nat.card_congr e).symm
  obtain ⟨v,hc⟩ := complete_chart π hd hn ct
  choose s hs es using fun k ↦ X.𝒪.exists_regAt (x := i z) (v k)
  have hs' := fun k ↦ X.regAt_𝒪.mp (hs k)
  refine ⟨t,s,r,hr.smul_twist (symbols_reg π e ht hs'),?_,tangents_reg π i hs',htr⟩
  apply generator_unit _ hu
  unfold symbols
  rw [show (fun k ↦ s k (i z)) = v from funext es]
  have sx := LogSch.unitsMap_strict π (i z)
  exact symbol_generator _ _ _ _ ((fam π).strictBasis sx hc) ((fam π).strictBasis_apply sx hc)

end Q478.Top60.Adj
