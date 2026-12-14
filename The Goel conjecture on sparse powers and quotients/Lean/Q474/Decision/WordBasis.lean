import Q474.Decision.RoundedRelation
import Q474.Arithmetic.LaurentKernel
import Q474.Arithmetic.Torsion

namespace Q474.Decision

variable {G : Type*} [CommGroup G] {n k : ℕ}

def WordsWithin (x : Fin n → G) (y : Fin k → G) (B : ℕ) : Prop :=
  ∀ i, ∃ u : Fin n → ℤ, (∀ j, (u j).natAbs ≤ B) ∧ groupWord x u = y i

def WordBasis (x : Fin n → G) (y : Fin k → G) (B : ℕ) : Prop :=
  (∀ u, groupWord y u = 1 → u = 0) ∧ WordsWithin x y B ∧ WordsWithin y x B

theorem groupWord_closure (x : Fin n → G) (y : G) (hy : y ∈ Subgroup.closure (Set.range x)) :
    ∃ u, groupWord x u = y := by
  refine Subgroup.closure_induction (p := fun z _ => ∃ u, groupWord x u = z) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    simp [groupWord]
  · exact ⟨0, by simp [groupWord]⟩
  · rintro b c _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, by simp [groupWord, zpow_add, Finset.prod_mul_distrib]⟩
  · rintro b _ ⟨u, rfl⟩
    exact ⟨-u, by simp [groupWord, Finset.prod_inv_distrib]⟩

theorem wordBound (x : Fin n → G) (y : Fin k → G)
    (h : ∀ i, ∃ u, groupWord x u = y i) :
    ∃ B : ℕ, ∀ C : ℕ, B ≤ C → WordsWithin x y C := by
  choose u hu using h
  refine ⟨Finset.univ.sup (fun i => Finset.univ.sup (fun j => (u i j).natAbs)), ?_⟩
  intro C hc i
  refine ⟨u i, ?_, hu i⟩
  intro j
  exact (Finset.le_sup (f := fun l => (u i l).natAbs) (Finset.mem_univ j)).trans
    ((Finset.le_sup (f := fun t => Finset.univ.sup (fun l => (u t l).natAbs))
      (Finset.mem_univ i)).trans hc)

theorem wordBasis_exists (x : Fin n → G)
    (ht : IsMulTorsionFree (Subgroup.closure (Set.range x))) :
    ∃ k : ℕ, ∃ y : Fin k → G, ∃ B : ℕ, WordBasis x y B := by
  classical
  let H := Subgroup.closure (Set.range x)
  let : IsMulTorsionFree H := ht
  let : Finite (Set.range x) := (Set.finite_range x).to_subtype
  let : Group.FG H := Group.closure_finite_fg (Set.range x)
  let : Module.Finite ℤ (Additive H) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨k, b⟩ : Σ k : ℕ, Module.Basis (Fin k) ℤ (Additive H) :=
    Module.basisOfFiniteTypeTorsionFree'
  let y := fun i => H.subtype (b i).toMul
  have hv (z : H) : groupWord y (b.equivFun (Additive.ofMul z)) = z.val := by
    have he := congrArg H.subtype (Arithmetic.laurentBasis_product b z)
    rw [map_prod] at he
    simp only [map_zpow] at he
    exact he
  obtain ⟨B, hb⟩ := wordBound x y (fun i => groupWord_closure x _ (b i).toMul.property)
  obtain ⟨C, hc⟩ := wordBound y x (fun i => ⟨_, hv ⟨x i, Subgroup.subset_closure ⟨i, rfl⟩⟩⟩)
  refine ⟨k, y, max B C, ?_, hb _ (le_max_left _ _), hc _ (le_max_right _ _)⟩
  intro u hu
  let z := (b.equivFun.symm u).toMul
  have he : b.equivFun (Additive.ofMul z) = u := b.equivFun.apply_symm_apply u
  have hz : z = 1 := by
    apply Subtype.ext
    exact (hv z).symm.trans (by rw [he, hu]; rfl)
  rw [← he, hz]
  exact map_zero b.equivFun

theorem WordBasis.independent {K : Type*} [Field K] {x : Fin n → Kˣ}
    {y : Fin k → Kˣ} {B : ℕ} (h : WordBasis x y B)
    (w : Fin k → ℤ) (hw : w ≠ 0) :
    Function.Injective (fun m : ℕ => (∏ i, (y i : K) ^ w i) ^ m) := by
  intro s t he
  have hp (r : ℕ) : ((groupWord y (fun i => w i * (r : ℤ)) : Kˣ) : K) =
      (∏ i, (y i : K) ^ w i) ^ r := by
    simp only [groupWord, zpow_mul, zpow_natCast, Finset.prod_pow,
      Units.val_pow_eq_pow_val, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  have hu : groupWord y (fun i => w i * (s : ℤ)) = groupWord y (fun i => w i * (t : ℤ)) :=
    Units.ext ((hp s).trans (he.trans (hp t).symm))
  have hz := h.1 (fun i => w i * (s : ℤ) - w i * (t : ℤ))
    ((groupWord_sub _ _ _).trans (div_eq_one.mpr hu))
  by_contra hst
  apply hw
  funext i
  have hv := congrFun hz i
  change w i * (s : ℤ) - w i * (t : ℤ) = 0 at hv
  rw [← mul_sub] at hv
  exact (mul_eq_zero.mp hv).resolve_right (by omega)

end Q474.Decision
