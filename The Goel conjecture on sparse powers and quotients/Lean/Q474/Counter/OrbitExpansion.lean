import Q474.Arithmetic.RecurrencePrime
import Q474.Counter.GroundRadical

/-! Transfer the two graph counts to the original number field and forget
the time coordinate. The error rate is chosen after the multiplicity bound. -/

open AlgebraicGeometry CategoryTheory Filter AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta
open Q474.Geometry Q474.Arithmetic
open scoped NumberField Classical

namespace Q474.Counter
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {n : ℕ}
local instance groundNumberExpansion : NumberField (ground K) := NumberField.of_module_finite K _
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

set_option maxHeartbeats 3600000 in
theorem orbit_expansion (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (p : Fin n → R) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (ht : ∀ i, ¬ p i ∣ clockElement K α)
    (D : ℕ) (slope : ℝ) (hslope : 0 < slope) :
    ∃ (N : ℕ) (U : Finset (FinPlace K)) (rate A : ℝ),
      0 < N ∧ (D : ℝ) * rate < slope ∧
      ∀ V : Finset (FinPlace K), U ⊆ V → ∃ B : ℝ,
      ∃ hz : ∀ m : ℕ, N ≤ m → ∀ j, recurrenceEval χ m (p j) ≠ 0,
      ∀ m : ℕ, ∀ hm : N ≤ m, (∑ j, absoluteHeight (supportPowers χ (p j) m)) ≤
        radical (radicalPlaces V m (fun j => recurrenceEval χ m (p j)) (hz m hm))
          (fun j => recurrenceEval χ m (p j)) +
          (rate * m + A * Real.log m + B) := by
  have hlocal (a : AddMonoidAlgebra K (Option α → ℤ)) :
      ∀ᶠ v in cofinite, ∀ z, orbitTest (𝟙 T) g hg v z →
        v.valuation (ground K) (z.toRingHom a) ≤ 1 := by
    filter_upwards [torus_local g hg a] with v hv z hz
    obtain ⟨m,hm,hu,rfl⟩ := hz
    rw [Scheme.pt.pt_id]
    exact hv m hm hu
  obtain ⟨hprime,hdis⟩ := embed_primes g hg χ hχ hinj p hp hd ht
  obtain ⟨l,hl⟩ := torus_graph_bound (fun j => torusEmbed (p j)) hprime hdis _ hlocal
  have hsum : 0 ≤ ∑ i, height (g i) := Finset.sum_nonneg fun _ _ => height_nonneg _
  obtain ⟨ε,hε,hr⟩ := graph_rate slope ((D : ℝ) * ∑ i, height (g i)) hslope
    (mul_nonneg (Nat.cast_nonneg D) hsum) l
  obtain ⟨C,E,V₀,_,hE,hne,hbound⟩ := hl ε hε
  obtain ⟨a,ha⟩ := torus_exception_bound g hg hind E hE hne
  obtain ⟨b,hb⟩ := torus_nonzero_family g hg hind (fun j => torusEmbed (p j))
    (fun j => (hprime j).ne_zero)
  let S := fun j => (torusEmbed (p j)).coeff.support
  let degree := ∑ j, ∑ u : ↥(S j), ((u.val none).natAbs : ℝ)
  refine ⟨max a b + 1, V₀.image (groundPlaceEquiv K).symm,
    ((l : ℝ) + 1) * ε * (∑ i, height (g i)), ((l : ℝ) + 1) * (1 + ε) + degree,
    Nat.succ_pos _, by linarith only [hr,hslope], ?_⟩
  intro V hV
  have hV₀ : V₀ ⊆ V.image (groundPlaceEquiv K) := by
    intro v hv
    exact Finset.mem_image.mpr ⟨_,hV (Finset.mem_image_of_mem _ hv),
      (groundPlaceEquiv K).apply_symm_apply v⟩
  have hz (m : ℕ) (hm : max a b + 1 ≤ m) (j : Fin n) : recurrenceEval χ m (p j) ≠ 0 := by
    have hm' : max a b < m := hm
    rw [← torusEmbed_eval g hg χ hχ m (Nat.zero_lt_of_lt hm')]
    exact hb m (max_lt_iff.mp hm').2 j
  refine ⟨((l : ℝ) + 1) * ((∑ v ∈ V, primeWeight v) + normalizedLogDiscriminant (ground K)) + C,
    hz, ?_⟩
  intro m hm
  have hm' : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) hm
  have ham := (max_lt_iff.mp (show max a b < m from hm)).1
  obtain ⟨hbase,htime,hx⟩ := torus_coordinates g hg m hm'
  have hgraph := hbound (torusOrbit g hg m) hbase (fun he => ham.not_ge (ha m he))
    (V.image (groundPlaceEquiv K)) hV₀ m hm'
  have htest (w : FinPlace (ground K)) (_ : w ∉ V.image (groundPlaceEquiv K))
      (hw : w.valuation (ground K) (m : ground K) = 1) :
      orbitTest (𝟙 T) g hg w ((torusOrbit g hg m).map (algebraMap K (ground K))) :=
    ⟨m,hm',hw,by rw [Scheme.pt.pt_id]⟩
  have heval (j : Fin n) :
      ((torusOrbit g hg m).map (algebraMap K (ground K))).toRingHom (torusEmbed (p j)) =
        algebraMap K (ground K) (recurrenceEval χ m (p j)) := by
    rw [torusOrbit, Sp.pt_map, Sp.toRingHom_pt, RingHom.comp_apply,
      torusEmbed_eval g hg χ hχ m hm']
  simp only [heval] at hgraph
  have hez (j : Fin n) : algebraMap K (ground K) (recurrenceEval χ m (p j)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (ground K)).injective).mpr (hz m hm j)
  have hcomp := hgraph hez htest
  have he (k : Option α) :
      (torusOrbit g hg m).toRingHom (single (Pi.basisFun ℤ (Option α) k) 1) =
        (torusOrbit g hg m).eval (stratumUnits (𝟙 T) k).val := by
    rw [stratumUnits_eval, Scheme.pt.pt_id]
  rw [ground_radical V m (fun j => recurrenceEval χ m (p j)) (hz m hm) hez, ground_weight] at hcomp
  simp only [he, torus_single_value, orbit_monomial _ g m hm' _ htime hx] at hcomp
  have hsup := supportPowers_total χ p g S (fun i => torusEmbed_support_value g χ hχ (p i))
    m hm' _ _ hcomp
  have hmul := mul_le_mul_of_nonneg_left (torus_height g hg m hm')
    (show 0 ≤ ((l : ℝ) + 1) * (ε : ℝ) by positivity)
  unfold degree
  linarith only [hsup,hmul]

end Q474.Counter
