import Q474.Geometry.TorusOpen
import Q474.Geometry.TorusFrame
import Q474.Geometry.PrimeLabels
import Q474.Geometry.LabelledCoordinates
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! Two truncated counts on the graph of the labelled Laurent polynomials.
All geometric data, including both boundaries and the error polarization,
are constructed here from the original prime elements. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter AddMonoidAlgebra
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
namespace Q474.Geometry
open scoped NumberField Classical
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {r : ℕ}
local instance groundNumberTorusGraph : NumberField (ground K) := NumberField.of_module_finite K _
attribute [local instance] IsProjective.isProper
local notation "T" => Sp (AddMonoidAlgebra K (α → ℤ))
local notation "P" => Sp K ⨯ PSpace (Option α)

private theorem torus_identity_value (x : (T).pt K) (a : α → ℤ) :
    x.eval (sectionCharacter (stratumUnits (𝟙 T)) a).val =
    x.toRingHom (single a 1) := by
  rw [← stratumUnits_monomial, Scheme.Hom.eval_spCoord]
  simp

set_option maxHeartbeats 6200000 in
theorem torus_graph_bound
    (p : Fin r → AddMonoidAlgebra K (α → ℤ)) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (test : FinPlace (ground K) → (T).pt (ground K) → Prop)
    (hlocal : ∀ b : AddMonoidAlgebra K (α → ℤ), ∀ᶠ v in cofinite, ∀ z, test v z →
      v.valuation (ground K) (z.toRingHom b) ≤ 1) :
    ∃ l : ℕ, ∀ ε : ℚ, 0 < ε →
    ∃ (C : ℤ) (E : Set (T)) (V₀ : Finset (FinPlace (ground K))),
      0 < C ∧ IsClosed E ∧ E ≠ Set.univ ∧
      ∀ x : (T).pt K, (Sp.map singleZeroRingHom).pt x = Sp.pt (RingHom.id K) → x.support ∉ E →
      ∀ V : Finset (FinPlace (ground K)), V₀ ⊆ V → ∀ m : ℕ, 0 < m →
        let z := x.map (algebraMap K (ground K))
        let v := fun i => z.toRingHom (p i)
        ∀ hv : ∀ i, v i ≠ 0,
        (∀ w : FinPlace (ground K), w ∉ V → w.valuation (ground K) (m : ground K) = 1 →
          test w z) →
        (∑ i, projectiveHeight (fun a : ↥(p i).coeff.support =>
          x.toRingHom (single a.val 1))) ≤
          radical (Counter.radicalPlaces V m v hv) v +
          (((l : ℝ) + 1) * (Real.log m + (∑ w ∈ V, primeWeight w) +
            (normalizedLogDiscriminant (ground K) + (ε : ℝ) *
              projectiveHeight (fun j : Option α => j.elim 1 (fun i =>
                x.toRingHom (single (Pi.basisFun ℤ α i) 1))))) + C) := by
  obtain ⟨hX, hπ, hL⟩ := projective_torus_ambient K α
  obtain ⟨e, he, heπ, hφ, hmem⟩ := torus_open (K := K) (α := α)
  have : IsDominant e :=
    ⟨e.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let π : P ⟶ Sp K := prod.fst
  let φ : P ⟶ PSpace (Option α) := prod.snd
  have : Mono (prod.lift π φ) := by unfold π φ; rw [prod.lift_fst_snd]; infer_instance
  let u := stratumUnits (𝟙 T)
  obtain ⟨B, f, hb, hB, hf, hu, hfe, hgen⟩ :=
    torus_frame π φ e u (stratumUnits_regular _) hφ hmem
  obtain ⟨Z, j, hZ, hj, hcart, hdis, hproper, hstalk, hz⟩ := prime_labels p hp hd
  let S := fun i => (p i).coeff.support
  let c := fun i a => (p i).coeff a
  have hs (i) : (S i).Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => (hp i).ne_zero (coeff_eq_zero.mp h))
  have hcoeff (i a) (ha : a ∈ S i) : c i a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hcut (i) (x) : (j i).ker.stalk x = Ideal.span
      {(∑ a ∈ S i, (e ≫ π).spCoord (c i a) * (sectionCharacter u a).val) x} := by
    have eq := stratumUnits_polynomial (𝟙 T) (p i)
    rw [Category.id_comp, Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap, RingHom.id_apply] at eq
    rw [hstalk, eq]
    unfold π
    rw [heπ]
  have htest := closed_stratum_test (𝟙 T) test
    (fun v a => v.valuation (ground K) a ≤ 1) hlocal
  simp only [Scheme.pt.pt_id] at htest
  obtain ⟨l, hl⟩ := labelled_coordinate_bound π hπ e hb hB f hf hu hgen u
    (stratumUnits_regular _) hfe φ hL hφ j hcart hdis hproper S hs c hcoeff hcut
    (fun i => Scheme.Hom.appTop (𝟙 T) (Sp.global (p i))) (by
      intro F _ z i hy
      rw [sp_global_value, Scheme.pt.pt_id]
      exact hz F z i hy) test htest
  refine ⟨l, fun ε hε => ?_⟩
  obtain ⟨C, E, V₀, hC, hE, hn, H⟩ := hl ε hε
  refine ⟨C, E, V₀, hC, hE, hn, ?_⟩
  intro x hx hxe V hV m hm
  have hx' : (e ≫ π).pt x = Sp.pt (RingHom.id K) := by
    unfold π
    rw [heπ, hx]
  have eq (i : α) : x.eval (u i).val = x.toRingHom (single (Pi.basisFun ℤ α i) 1) := by
    rw [← torus_identity_value, sectionCharacter_basis]
  have H' := H x hx' hxe V hV m hm
  simp only [sp_global_value, Scheme.pt.pt_id, eq] at H'
  simpa only [u, torus_identity_value] using H'

end Q474.Geometry
