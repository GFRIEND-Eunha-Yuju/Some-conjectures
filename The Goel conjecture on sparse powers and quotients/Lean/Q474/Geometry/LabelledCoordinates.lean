import Q474.Geometry.LabelledGraph

/-! The graph bound with an arbitrary finite set of torus coordinates.
Only the determinant calculation needs a numbering of the coordinates. -/

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry (Big SmoothN)

namespace Q474.Geometry
open scoped NumberField Classical
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {T X : Scheme.{0}}
  [IsIntegral T] [IsAffine T] [IsIntegral X] {r : ℕ}
local instance groundNumberCoordinates : NumberField (ground K) := NumberField.of_module_finite K _
attribute [local instance] IsProjective.isProper

set_option maxHeartbeats 3300000 in
theorem labelled_coordinate_bound
    (π : X ⟶ Sp K) [IsProjective π] (h : SmoothN π (Fintype.card α))
    (e : T ⟶ X) [IsOpenImmersion e] [IsDominant e] [Smooth (e ≫ π)]
    {B : X.IdealSheafData} (hb : B.IsCartier)
    (he : (B.support : Set X) = (Set.range e)ᶜ)
    (f : α → X.Raw) (hf : ∀ i, X.RegOn (Set.range e) (f i))
    (hu : ∀ i x, x ∈ Set.range e → IsUnit (f i x))
    (hgen : letI := π.spFn.toAlgebra
            IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤)
    (u : α → T.Rawˣ) (hreg : ∀ i x, T.RegAt x (u i).val)
    (hu' : ∀ i, e.rawMap (f i) = (u i).val)
    (φ : X ⟶ PSpace (Option α)) (hL : Big (φ.lineMap (PSpace.O1 (Option α))))
    (hφ : PSpace.HasCoords (e ≫ φ) (fun j => j.elim 1 (fun i => (u i).val)))
    {Z : Fin r → Scheme.{0}} [∀ i, IsIntegral (Z i)]
    (j : ∀ i, Z i ⟶ T) [∀ i, IsClosedImmersion (j i)]
    (hc : ∀ i, (j i).ker.IsCartier)
    (hd : ∀ i l, i ≠ l → ¬ Set.range (j i) ⊆ Set.range (j l))
    (hp : ∀ i, Set.range (j i) ≠ Set.univ)
    (S : Fin r → Finset (α → ℤ)) (hs : ∀ i, (S i).Nonempty)
    (c : Fin r → (α → ℤ) → K) (hcoeff : ∀ i a, a ∈ S i → c i a ≠ 0)
    (hcut : ∀ i x, (j i).ker.stalk x = Ideal.span
      {(∑ a ∈ S i, (e ≫ π).spCoord (c i a) * (sectionCharacter u a).val) x})
    (g : Fin r → Γ(T, ⊤))
    (hz : ∀ (F : Type) [Field F] (z : T.pt F) (i : Fin r), z.support ∈ Set.range (j i) →
      (T.isoSpec.hom.pt z).toRingHom (g i) = 0)
    (test : FinPlace (ground K) → T.pt (ground K) → Prop)
    (hlocal : ∀ b : Γ(T, ⊤), ∀ᶠ v in cofinite, ∀ z, test v z →
      v.valuation (ground K) ((T.isoSpec.hom.pt z).toRingHom b) ≤ 1) :
    ∃ l : ℕ, ∀ ε : ℚ, 0 < ε →
    ∃ (C : ℤ) (E : Set T) (V₀ : Finset (FinPlace (ground K))),
      0 < C ∧ IsClosed E ∧ E ≠ Set.univ ∧
      ∀ x : T.pt K, (e ≫ π).pt x = Sp.pt (RingHom.id K) → x.support ∉ E →
      ∀ V : Finset (FinPlace (ground K)), V₀ ⊆ V → ∀ m : ℕ, 0 < m →
        let z := x.map (algebraMap K (ground K))
        let v := fun i => (T.isoSpec.hom.pt z).toRingHom (g i)
        ∀ hv : ∀ i, v i ≠ 0,
        (∀ w : FinPlace (ground K), w ∉ V → w.valuation (ground K) (m : ground K) = 1 →
          test w z) →
        (∑ i, projectiveHeight (fun a : ↥(S i) => x.eval (sectionCharacter u a.val).val)) ≤
          radical (Counter.radicalPlaces V m v hv) v +
          (((l : ℝ) + 1) * (Real.log m + (∑ w ∈ V, primeWeight w) +
            (normalizedLogDiscriminant (ground K) + (ε : ℝ) *
              projectiveHeight (fun j : Option α => j.elim 1 (fun i => x.eval (u i).val)))) + C) := by
  let d := (Fintype.equivFin α).symm
  let w : (α → ℤ) ≃ (Fin (Fintype.card α) → ℤ) :=
    { toFun := fun a => a ∘ d
      invFun := fun a => a ∘ d.symm
      left_inv := fun a => by funext i; simp
      right_inv := fun a => by funext i; simp }
  let S' := fun i => (S i).map w.toEmbedding
  have heval (a) : sectionCharacter (u ∘ d) (w a) = sectionCharacter u a :=
    Fintype.prod_equiv d _ _ (fun _ => rfl)
  have hs' (i) : (S' i).Nonempty := (hs i).map
  have hc' (i) (b) (h : b ∈ S' i) : c i (w.symm b) ≠ 0 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hcoeff i a ha
  have hcut' (i) (x) : (j i).ker.stalk x = Ideal.span
      {(∑ a ∈ S' i, (e ≫ π).spCoord (c i (w.symm a)) *
        (sectionCharacter (u ∘ d) a).val) x} := by
    simp only [S', Finset.sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply, heval]
    exact hcut i x
  have hgen' : letI := π.spFn.toAlgebra
      IntermediateField.adjoin K (Set.range fun i => X.atGen ((f ∘ d) i)) = ⊤ := by
    let _ := π.spFn.toAlgebra
    have hr : Set.range (fun i => X.atGen ((f ∘ d) i)) =
        Set.range (fun i => X.atGen (f i)) :=
      d.surjective.range_comp (fun i => X.atGen (f i))
    rw [hr]
    exact hgen
  obtain ⟨l, hl⟩ := labelled_graph_bound π h e hb he (f ∘ d) (fun i => hf (d i))
    (fun i => hu (d i)) hgen' (u ∘ d) (fun i => hreg (d i)) (fun i => hu' (d i))
    _ hL _ (PSpace.generates_pull_X φ) j hc hd hp S' hs' (fun i a => c i (w.symm a))
    hc' hcut' g hz test hlocal
  refine ⟨l, fun ε hε => ?_⟩
  obtain ⟨C, E, V₀, hC, hE, hn, H⟩ := hl ε hε
  refine ⟨C, E, V₀, hC, hE, hn, ?_⟩
  intro x hx hE' V hV m hm z v hv htest
  have hh := H x hx hE' V hV m hm hv htest
  let t := fun i => x.eval (e.rawMap (φ.rawMap (PSpace.X i)))
  have heq : projectiveHeight (fun j : Option α => j.elim 1 (fun i => x.eval (u i).val)) =
      projectiveHeight t := by
    have eq (i : Option α) : i.elim 1 (fun i => x.eval (u i).val) = x.eval hφ.unit.val * t i := by
      have h' := congrArg x.eval (hφ.unit_mul i)
      rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, map_mul] at h'
      cases i with
      | none => exact (map_one x.eval).symm.trans h'.symm
      | some j => exact h'.symm
    rw [funext eq]
    exact projectiveHeight_mul (Set.finite_range t) (hφ.unit.isUnit.map x.eval).ne_zero
  rw [heq]
  apply le_trans _ hh
  apply Finset.sum_le_sum
  intro i _
  apply projectiveHeight_mono (Set.finite_range _)
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨w a.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩,
    congrArg (fun v : T.Rawˣ => x.eval v.val) (heval a.val)⟩

end Q474.Geometry
