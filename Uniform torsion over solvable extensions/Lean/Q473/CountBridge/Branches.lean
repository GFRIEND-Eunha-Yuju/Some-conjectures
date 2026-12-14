import Q473.CountBridge.Descent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace Q473.Height
namespace Q473.CountBridge
universe u
variable {k : Type u} [Field k]

/-- A component of a local model lies over a finite cover of an affine stratum.
Its morphism to the covering scheme is either finite or smooth with the
geometric rank data and a map out of a fiber power. -/
structure Branch (admissible : Problem k → Prop)
    (target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop) (r d : ℕ) where
  A : Scheme.{u}
  B : Scheme.{u}
  X : Scheme.{u}
  affine : IsAffine A
  π : B ⟶ A
  finite : AlgebraicGeometry.IsFinite π
  x : X ⟶ B
  β : B ⟶ ptSpec k
  model : AlgebraicGeometry.IsFinite x ∨
    ∃ F : SmoothStratum admissible r d,
    (Dense (sectionPoints F.β) → Nonempty (PowerMap F.x F.β target)) ∧
    ∃ e : X ≅ F.X, ∃ f : B ≅ F.B, e.hom ≫ F.x = x ≫ f.hom ∧ f.hom ≫ F.β = β

variable {admissible : Problem k → Prop}
variable {target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop} {r d : ℕ}

def Branch.lifts (C : Branch admissible target r d) (a : ptSpec k ⟶ C.A) :=
  {v : ptSpec k ⟶ C.X // v ≫ C.x ≫ C.π = a ∧ v ≫ C.x ≫ C.β = 𝟙 _}

theorem Branch.uniform (C : Branch admissible target r d)
    (lang : LangFor target) (ih : LowerBounds admissible r d) :
    UniformFiberBound C.x C.β := by
  haveI := C.affine
  haveI := C.finite
  rcases C.model with hf | ⟨F, maps, e, f, he, hf⟩
  · haveI := hf
    haveI : IsAffine C.B := isAffine_of_isAffineHom C.π
    obtain ⟨M, hM⟩ := finite_affine_fibre_bound C.x
    exact ⟨M, fun b _ => hM k b⟩
  · obtain ⟨M, hM⟩ := F.bound_if_dense maps lang ih
    refine ⟨M, ?_⟩
    intro b hb
    have hb' : (b ≫ f.hom) ≫ F.β = 𝟙 _ := by rw [Category.assoc, hf, hb]
    let j : FiberPoints C.x b → FiberPoints F.x (b ≫ f.hom) := fun p =>
      ⟨p.val ≫ e.hom, by rw [Category.assoc, he, ← Category.assoc, p.property]⟩
    apply (hM _ hb').of_injective j
    intro p q h
    apply Subtype.ext
    apply (cancel_mono e.hom).mp
    exact congrArg (fun t : FiberPoints F.x (b ≫ f.hom) => t.val) h

theorem Branch.bound (C : Branch admissible target r d)
    (lang : LangFor target) (ih : LowerBounds admissible r d) :
    ∃ N : ℕ, ∀ a : ptSpec k ⟶ C.A, PointBound (C.lifts a) N := by
  haveI := C.affine
  haveI := C.finite
  obtain ⟨M, hM⟩ := C.uniform lang ih
  obtain ⟨D, hD⟩ := finite_affine_fibre_bound C.π
  refine ⟨D*M, ?_⟩
  intro a
  let j : C.lifts a → FiberPoints C.π a :=
    fun p => ⟨p.val ≫ C.x, (Category.assoc _ _ _).trans p.property.1⟩
  apply PointBound.of_fibres j (hD k a)
  intro b
  by_cases hb : b.val ≫ C.β = 𝟙 _
  · let l : {p : C.lifts a // j p = b} → FiberPoints C.x b.val :=
      fun p => ⟨p.val.val, congrArg (fun u : FiberPoints C.π a => u.val) p.property⟩
    apply (hM _ hb).of_injective l
    intro p q h
    exact Subtype.ext (Subtype.ext (congrArg (fun u : FiberPoints C.x b.val => u.val) h))
  · intro n f _
    by_cases hn : 0 < n
    · let p := f ⟨0,hn⟩
      apply (hb ?_).elim
      rw [← p.property]
      change (p.val.val ≫ C.x) ≫ C.β = 𝟙 _
      exact (Category.assoc _ _ _).trans p.val.property.2
    · exact (Nat.le_of_not_gt hn).trans (Nat.zero_le M)

/-- A finite union of possibly overlapping images of branch fibres. -/
theorem bound_by_branches {N : ℕ} (C : Fin N → Branch admissible target r d)
    (lang : LangFor target) (ih : LowerBounds admissible r d) :
    ∃ M : ℕ, ∀ (a : ∀ i, ptSpec k ⟶ (C i).A),
      PointBound (Σ i, (C i).lifts (a i)) M := by
  choose c hc using fun i => (C i).bound lang ih
  refine ⟨N * Finset.univ.sup c, ?_⟩
  intro a
  have hN : PointBound (Fin N) N := by
    intro n f hf
    simpa using Fintype.card_le_of_injective f hf
  apply PointBound.of_fibres Sigma.fst hN
  intro i
  apply ((hc i (a i)).mono (Finset.le_sup (f := c) (Finset.mem_univ i))).of_surjective
    (fun p => ⟨⟨i,p⟩,rfl⟩)
  rintro ⟨⟨j,p⟩,h⟩
  change j = i at h
  subst j
  exact ⟨p,rfl⟩

end Q473.CountBridge
