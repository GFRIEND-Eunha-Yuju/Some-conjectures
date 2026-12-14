import Q475.WronskianModel

open Filter

namespace Q475

/-- Choose one point satisfying R and all the finitely many valuation
conditions. The ratios then have trivial divisor at every place. -/
theorem select_constant_ratios {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    {n : ℕ} (P : DivisorSystem K F) (U : Ultrafilter ι) (y : ι → Fin n → F)
    (R : ι → Prop) (hR : ∀ᶠ a in (U : Filter ι), R a)
    (hy : ∀ᶠ a in (U : Filter ι), ∀ i, y a i ≠ 0)
    (S : Finset (F → ℤ)) (hs : ∀ ν ∈ S, ν ∈ P.places)
    (hsupp : ∀ᶠ a in (U : Filter ι), ∀ ν ∈ P.places, ν ∉ S → ∀ i, ν (y a i) = 0)
    (hconst : ∀ ν ∈ P.places, ∃ v : Fin n → ℤ,
      ∀ᶠ a in (U : Filter ι), (fun i => ν (y a i)) = v) :
    ∃ b, R b ∧ ∀ᶠ a in (U : Filter ι), ∀ i, ∃ c : K, algebraMap K F c = y a i / y b i := by
  classical
  choose v hv using fun ν : ↥S => hconst ν.val (hs _ ν.property)
  have hev : ∀ᶠ a in (U : Filter ι), ∀ ν : ↥S, (fun i => ν.val (y a i)) = v ν :=
    eventually_all.mpr hv
  obtain ⟨b, hb, hby, hbs, hbv⟩ := (hR.and (hy.and (hsupp.and hev))).exists
  refine ⟨b, hb, ?_⟩
  filter_upwards [hy, hsupp, hev] with a hay has hav
  intro i
  apply P.constants _ (div_ne_zero (hay i) (hby i))
  intro ν hν
  rw [P.div ν hν _ _ (hay i) (hby i), sub_eq_zero]
  by_cases h : ν ∈ S
  · exact congrFun ((hav ⟨ν, h⟩).trans (hbv ⟨ν, h⟩).symm) i
  · exact (has ν hν h i).trans (hbs ν hν h i).symm

end Q475
