import Q474.TorusHeight
import Q474.Counter.OrbitGraphPlaces

open AlgebraicGeometry CategoryTheory Filter AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta

namespace Q474.Geometry
open scoped NumberField Classical
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {n : ℕ}
local instance groundNumberIsolation : NumberField (ground K) := NumberField.of_module_finite K _
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))

theorem torus_single_value (x : (T).pt K) (u : Option α → ℤ) :
    x.toRingHom (single u 1) = x.eval (sectionCharacter (stratumUnits (𝟙 T)) u).val := by
  rw [sectionCharacter_value, torus_monomial_eval]
  simp only [stratumUnits_eval, Scheme.pt.pt_id]

theorem torus_mapped_value (g : α → K) (hg : ∀ i, g i ≠ 0) (m : ℕ) (hm : 0 < m)
    (p : AddMonoidAlgebra K (Option α → ℤ)) :
    algebraMap K (ground K) (torusEvaluation (orbitTuple g hg m) p) =
      ∑ u : ↥p.coeff.support, algebraMap K (ground K) (p.coeff u.val) *
        algebraMap K (ground K) ((torusOrbit g hg m).eval
          (sectionCharacter (stratumUnits (𝟙 T)) u.val).val) := by
  obtain ⟨_,ht,he⟩ := torus_coordinates g hg m hm
  rw [torus_evaluation g hg m hm, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, Counter.orbit_monomial _ g m hm _ ht he]

set_option maxHeartbeats 3000000 in
theorem torus_graph_isolation (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (hp : ∀ i, p i ≠ 0)
    (i : Fin n) (hi : 1 < ((p i).coeff.support.image (fun w => w ∘ some)).card)
    (S : Finset (FinPlace (ground K)))
    (graph : ∃ l : ℕ, ∀ ε : ℚ, 0 < ε →
      ∃ (C : ℤ) (E : Set T) (V₀ : Finset (FinPlace (ground K))),
        0 < C ∧ IsClosed E ∧ E ≠ Set.univ ∧
        ∀ x : (T).pt K, (Sp.map singleZeroRingHom).pt x = Sp.pt (RingHom.id K) → x.support ∉ E →
        ∀ V : Finset (FinPlace (ground K)), V₀ ⊆ V → ∀ m : ℕ, 0 < m →
        let z := x.map (algebraMap K (ground K))
        let v := fun j => z.toRingHom (p j)
        ∀ hv : ∀ j, v j ≠ 0,
        (∀ w : FinPlace (ground K), w ∉ V → w.valuation (ground K) (m : ground K) = 1 →
          orbitTest (𝟙 T) g hg w z) →
        (∑ j, projectiveHeight (fun a : ↥(p j).coeff.support => x.toRingHom (single a.val 1))) ≤
          radical (Counter.radicalPlaces V m v hv) v +
          (((l : ℝ) + 1) * (Real.log m + (∑ w ∈ V, primeWeight w) +
            (normalizedLogDiscriminant (ground K) + (ε : ℝ) *
              projectiveHeight (fun j : Option (Option α) => j.elim 1
                (fun k => x.toRingHom (single (Pi.basisFun ℤ (Option α) k) 1))))) + C)) :
    ∃ B : ℕ, ∀ m : ℕ, B < m →
      let z := fun j => algebraMap K (ground K) (torusEvaluation (orbitTuple g hg m) (p j))
      ∃ v : FinPlace (ground K), v ∉ S ∧ v.valuation (ground K) (m : ground K) = 1 ∧
        (Counter.placeOrder v (ground K)).ord (z i) = 1 ∧
        ∀ j, j ≠ i → (Counter.placeOrder v (ground K)).ord (z j) = 0 := by
  obtain ⟨l,hl⟩ := graph
  obtain ⟨ε,hε,V₁,hV₁⟩ := Counter.orbit_graph_places (algebraMap K (ground K))
    (stratumUnits (𝟙 T)) g hg hind (fun j => (p j).coeff.support)
    (fun j => Finsupp.support_nonempty_iff.mpr (fun h => hp j (coeff_eq_zero.mp h)))
    (fun j => (p j).coeff) l i hi
  obtain ⟨C,E,V₀,_,hE,hne,hbound⟩ := hl ε hε
  obtain ⟨a,ha⟩ := torus_exception_bound g hg hind E hE hne
  obtain ⟨b,hb⟩ := torus_nonzero_family g hg hind p hp
  let V := V₁ ∪ (V₀ ∪ S)
  obtain ⟨c,d,hcd⟩ := hV₁ V (Finset.subset_union_left) C
  refine ⟨max (max a b) (cutoff c d), ?_⟩
  intro m hm
  obtain ⟨hab,hcut⟩ := max_lt_iff.mp hm
  obtain ⟨ham,hbm⟩ := max_lt_iff.mp hab
  have hm' := Nat.zero_lt_of_lt ham
  obtain ⟨hbase,ht,hx⟩ := torus_coordinates g hg m hm'
  let z := fun j => algebraMap K (ground K) (torusEvaluation (orbitTuple g hg m) (p j))
  have hz : ∀ j, z j ≠ 0 := fun j =>
    (map_ne_zero_iff _ (algebraMap K (ground K)).injective).mpr (hb m hbm j)
  have hgraph := hbound (torusOrbit g hg m) hbase (fun he => ham.not_ge (ha m he)) V
    (Finset.subset_union_left.trans Finset.subset_union_right) m hm'
  have htest (w : FinPlace (ground K)) (_ : w ∉ V)
      (hw : w.valuation (ground K) (m : ground K) = 1) :
      orbitTest (𝟙 T) g hg w ((torusOrbit g hg m).map (algebraMap K (ground K))) :=
    ⟨m,hm',hw,by rw [Scheme.pt.pt_id]⟩
  have heval (j : Fin n) :
      ((torusOrbit g hg m).map (algebraMap K (ground K))).toRingHom (p j) = z j := by
    rw [torusOrbit, Sp.pt_map, Sp.toRingHom_pt, RingHom.comp_apply]
  simp only [heval] at hgraph
  have hcomp := hgraph hz htest
  have he (k : Option α) :
      (torusOrbit g hg m).toRingHom (single (Pi.basisFun ℤ (Option α) k) 1) =
        (torusOrbit g hg m).eval (stratumUnits (𝟙 T) k).val := by
    rw [stratumUnits_eval, Scheme.pt.pt_id]
  simp only [he, torus_single_value] at hcomp
  obtain ⟨v,hv,hu,hord⟩ := hcd m hcut _ ht hx z hz
    (fun j => torus_mapped_value g hg m hm' (p j)) _ (torus_height g hg m hm') hcomp
  exact ⟨v,fun hs => hv (Finset.mem_union_right _ (Finset.mem_union_right _ hs)),hu,hord⟩

end Q474.Geometry
