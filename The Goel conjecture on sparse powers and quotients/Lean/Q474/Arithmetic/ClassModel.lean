import Q474.Arithmetic.TermModel
import Q474.Arithmetic.Restriction
import Q474.Decision.CodedMerge
import Q474.Counter.PowerGroup

/-! Simultaneous subgroup and lattice coordinates for a cleared class. -/
namespace Q474.Arithmetic.StackField
open MonoidAlgebra Q474.Decision Q474.Decision.FieldCode
variable {K : Type} [Field K] {k : ℕ}
local notation "Λ" => Multiplicative (Fin k → ℤ)

theorem range_coordinates (χ : Λ →* Kˣ) (hi : Function.Injective χ) :
    ∃ u : χ.range →* Λ, Function.Injective u ∧ χ.comp u = χ.range.subtype := by
  choose f hf using fun x : χ.range => show ∃ b, χ b = x.val from x.property
  let u : χ.range →* Λ :=
    { toFun := f
      map_one' := hi ((hf 1).trans (map_one χ).symm)
      map_mul' := by intro a b; apply hi; rw [hf, map_mul, hf, hf]; rfl }
  refine ⟨u,fun a b h => Subtype.ext ?_,MonoidHom.ext hf⟩
  exact (hf a).symm.trans ((congrArg χ h).trans (hf b))

theorem subgroup_unique {H : Subgroup Kˣ} (u : H →* Λ) (hi : Function.Injective u) :
    UniqueProds H := by
  let f : H →ₙ* (Fin k → Multiplicative ℤ) :=
    { toFun := fun x i => Multiplicative.ofAdd ((u x).toAdd i)
      map_mul' := by
        intro x y
        funext i
        rw [map_mul]
        rfl }
  have hf : Function.Injective f := by
    intro a b h
    apply hi
    apply Multiplicative.toAdd.injective
    exact funext fun i => congrArg Multiplicative.toAdd (congrFun h i)
  exact UniqueProds.of_injective_mulHom f hf inferInstance

theorem support_transfer {H : Subgroup Kˣ} (u : H →* Λ) (hi : Function.Injective u)
    (R : MonoidAlgebra (Polynomial K) H) {γ : H} (hγ : γ ∈ R.coeff.support) :
    u γ ∈ (mapDomainRingHom (Polynomial K) u R).coeff.support := by
  have he := congrArg (fun P : MonoidAlgebra (Polynomial K) H => P.coeff γ)
    (project_embedding u hi R)
  change (comapDomain u hi (mapDomainRingHom (Polynomial K) u R)).coeff γ = R.coeff γ at he
  rw [coeff_comapDomain] at he
  apply Finsupp.mem_support_iff.mpr
  exact fun h => Finsupp.mem_support_iff.mp hγ (he.symm.trans h)

variable [NumberField K]

theorem cleared_lattice_models (F G : List (K × Polynomial K)) (r : ℕ) :
    ∃ (k : ℕ) (y : Fin k → Kˣ), Function.Injective (basisCharacter y) ∧
      (∀ a : Fin k → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, (y i : K) ^ a i) ^ m)) ∧
      ∃ P Q, Models (basisCharacter y).range.subtype (clearedTerms F 1 r) P ∧
        Models (basisCharacter y).range.subtype (clearedTerms G 1 r) Q := by
  classical
  let L := clearedTerms F 1 r ++ clearedTerms G 1 r
  let w := torsionStep (Module.finrank ℚ K) 1
  have hx (i : Fin L.length) : ∃ x : Kˣ, (x : K) ^ w = (L.get i).1 := by
    rcases List.mem_append.mp (List.get_mem L i) with h | h
    · exact clearedTerms_power F 1 r h
    · exact clearedTerms_power G 1 r h
  choose b hb using hx
  have ht : IsMulTorsionFree (Counter.powerGroup b w) :=
    .of_not_isOfFinOrder fun z hz hfin =>
      hz (Counter.powerGroup_torsionFree b w (torsionStep_pos _ Nat.zero_lt_one)
        (torsionStep_kills 1) z hfin)
  obtain ⟨k,y,B,hy⟩ := wordBasis_exists (fun i => b i ^ w) ht
  have hl (z : K × Polynomial K) (hz : z ∈ L) :
      ∃ γ : (basisCharacter y).range, ((basisCharacter y).range.subtype γ : K) = z.1 := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    obtain ⟨a,_,ha⟩ := hy.2.2 i
    refine ⟨⟨b i ^ w,Multiplicative.ofAdd a,ha⟩,?_⟩
    change ((b i ^ w : Kˣ) : K) = _
    rw [Units.val_pow_eq_pow_val, hb]
  obtain ⟨P,hP⟩ := model_exists (basisCharacter y).range.subtype (clearedTerms F 1 r)
    (reducedTerms_nodup _) (fun z hz => (reducedTerms_nonzero _ z hz).2)
    (fun z hz => hl z (List.mem_append.mpr (Or.inl hz)))
  obtain ⟨Q,hQ⟩ := model_exists (basisCharacter y).range.subtype (clearedTerms G 1 r)
    (reducedTerms_nodup _) (fun z hz => (reducedTerms_nonzero _ z hz).2)
    (fun z hz => hl z (List.mem_append.mpr (Or.inr hz)))
  exact ⟨k,y,basisCharacter_injective hy,hy.independent,P,Q,hP,hQ⟩

end Q474.Arithmetic.StackField
