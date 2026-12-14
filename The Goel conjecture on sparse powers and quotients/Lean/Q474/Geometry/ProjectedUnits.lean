import Q474.Geometry.UnitCharacter
import Q474.Geometry.ProjectiveUnits
import Q474.Geometry.OrbitResolution

/-! From an integral stratum and its invertible coordinates to the
resolution of the actual character quotient. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {K α κ : Type} [Field K] [CharZero K] [Fintype α] [Fintype κ]
    {W : Scheme.{0}} [IsIntegral W] [NoetherianSpace W]

set_option maxHeartbeats 3000000 in
/-- No input model or map to a quotient is required. Outside the pulled
back exception, the lifted point has the original field and its homogeneous
coordinates are a common nonzero multiple of the character values. -/
theorem stratum_model_data (ρ : W ⟶ Sp K) (f : α → W.Rawˣ)
    (hf : ∀ i w, W.RegAt w (f i).val) :
    letI := ρ.spFn.toAlgebra
    ∀ e : minimalDifferenceLattice (genericEquations K (fun i => W.atGen (f i).val))
        ≃ₗ[ℤ] (κ → ℤ),
    ∃ (X Y : Scheme.{0}) (π : X ⟶ Sp K) (q : W ⟶ X) (p : Y ⟶ X)
      (T : X.Opens) (φ : X ⟶ PSpace (Option κ)),
      let D := p ⁻¹' (T : Set X)ᶜ
      IsIntegral X ∧ IsProjective π ∧ IsClosedImmersion (Limits.prod.lift π φ) ∧
      IsDominant q ∧
      PSpace.HasCoords (q ≫ φ) (fun i => i.elim 1 (fun j => (quotientUnits e f j).val)) ∧
      (∀ x, x ∈ T ↔ ∀ i, IsUnit (φ.rawMap (PSpace.X i) x)) ∧
      q ≫ π = ρ ∧ Set.range q ⊆ (T : Set X) ∧
      Resolves π (T : Set X)ᶜ p ∧ IsProjective p ∧ Big (logCanonical (p ≫ π) D) ∧
      ∀ E : Set Y, IsClosed E → E ≠ Set.univ →
        ∃ Z : Set W, IsClosed Z ∧ Z ≠ Set.univ ∧
          ∀ {L : Type} [Field L] (z : W.pt L), z.support ∉ Z →
            ∃ y : Y.pt L, p.pt y = q.pt z ∧ (p ≫ π).pt y = ρ.pt z ∧
              y.support ∉ E ∧ y.support ∉ D ∧
              ∃ c : L, c ≠ 0 ∧ ∀ i : Option κ,
                c * y.eval ((p ≫ φ).rawMap (PSpace.X i)) =
                  i.elim 1 (fun j => z.eval (quotientUnits e f j).val) := by
  let _ := ρ.spFn.toAlgebra
  intro e
  let t := fun j => (quotientUnits e f j).val
  have ht : ∀ j w, W.RegAt w (t j) :=
    fun j w => sectionCharacter_reg f hf (e.symm (Pi.basisFun ℤ κ j)).val w
  have hu : ∀ j w, IsUnit (t j w) :=
    fun j w => Pi.isUnit_iff.mp (quotientUnits e f j).isUnit w
  obtain ⟨X, π, q, φ, T, g, hi, hp, hc, hq, hπ, ht', hφ, hT, hg, hg', he, hgen⟩ :=
    projective_unit_model ρ t ht hu
  let _ := π.spFn.toAlgebra
  have hcomm (a : K) : q.mapFn (π.spFn a) = ρ.spFn a := by
    rw [← q.spFn_comp π a, hπ]
  let σ : X.Fn →ₐ[K] W.Fn := { q.mapFn with commutes' := hcomm }
  let x := fun i => W.atGen (f i).val
  have hx : ∀ i, x i ≠ 0 := fun i => ((f i).isUnit.map W.atGen).ne_zero
  have hcoord (i : κ) : σ (X.atGen (g i)) = projectedCoordinates e x hx i := by
    change q.mapFn _ = _
    rw [← q.atGen_rawMap, he i]
    exact quotientUnits_value e f W.atGen i
  have hrange : (⊤ : IntermediateField K X.Fn).map σ =
      IntermediateField.adjoin K (Set.range (projectedCoordinates e x hx)) := by
    rw [← hgen, IntermediateField.adjoin_map, ← Set.range_comp]
    exact congrArg (fun s => IntermediateField.adjoin K (Set.range s)) (funext hcoord)
  obtain ⟨Y, p, hr, hproj, hb, lift⟩ := projected_orbit_model π q T
    ⟨_, ht' (Set.mem_range_self (genericPoint W))⟩ x hx e g hg hg' σ hrange hcoord
  refine ⟨X, Y, π, q, p, T, φ, hi, hp, hc, hq, hφ, hT, hπ, ht', hr, hproj, hb, ?_⟩
  intro E hc hn
  obtain ⟨Z, hz, hz', hs⟩ := lift E hc hn
  refine ⟨Z, hz, hz', ?_⟩
  intro L _ z hZ
  obtain ⟨y, ⟨hy, hy', hπ', _⟩, _⟩ := hs z hZ
  rw [hπ] at hπ'
  refine ⟨y, hy, hπ', fun h => hy' (.inl h), fun h => hy' (.inr h), z.eval hφ.unit.val,
    (hφ.unit.isUnit.map z.eval).ne_zero, ?_⟩
  intro i
  have hp' : (p ≫ φ).pt y = (q ≫ φ).pt z := by
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, hy]
  rw [← Scheme.pt.eval_pt (p ≫ φ), hp', Scheme.pt.eval_pt (q ≫ φ), ← map_mul,
    hφ.unit_mul]
  cases i with
  | none => exact map_one _
  | some j => rfl

theorem stratum_model (ρ : W ⟶ Sp K) (f : α → W.Rawˣ)
    (hf : ∀ i w, W.RegAt w (f i).val) :
    letI := ρ.spFn.toAlgebra
    ∀ e : minimalDifferenceLattice (genericEquations K (fun i => W.atGen (f i).val))
        ≃ₗ[ℤ] (κ → ℤ),
    ∃ (X Y : Scheme.{0}) (π : X ⟶ Sp K) (q : W ⟶ X) (p : Y ⟶ X)
      (T : X.Opens) (φ : X ⟶ PSpace (Option κ)),
      let D := p ⁻¹' (T : Set X)ᶜ
      IsIntegral X ∧ IsProjective π ∧ q ≫ π = ρ ∧ Set.range q ⊆ (T : Set X) ∧
      Resolves π (T : Set X)ᶜ p ∧ IsProjective p ∧ Big (logCanonical (p ≫ π) D) ∧
      ∀ E : Set Y, IsClosed E → E ≠ Set.univ →
        ∃ Z : Set W, IsClosed Z ∧ Z ≠ Set.univ ∧
          ∀ {L : Type} [Field L] (z : W.pt L), z.support ∉ Z →
            ∃ y : Y.pt L, p.pt y = q.pt z ∧ (p ≫ π).pt y = ρ.pt z ∧
              y.support ∉ E ∧ y.support ∉ D ∧
              ∃ c : L, c ≠ 0 ∧ ∀ i : Option κ,
                c * y.eval ((p ≫ φ).rawMap (PSpace.X i)) =
                  i.elim 1 (fun j => z.eval (quotientUnits e f j).val) := by
  let _ := ρ.spFn.toAlgebra
  intro e
  obtain ⟨X, Y, π, q, p, T, φ, hi, hp, _, _, _, _, hπ, rest⟩ := stratum_model_data ρ f hf e
  exact ⟨X, Y, π, q, p, T, φ, hi, hp, hπ, rest⟩

end Q474.Geometry

