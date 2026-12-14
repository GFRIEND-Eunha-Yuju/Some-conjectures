import Q474.Decision.Subring

namespace Q474.Decision

variable {K ι : Type*} [Field K]

theorem horner_scale (a x : K) (cs : List K) :
    horner x (cs.map (fun c => a * c)) = a * horner x cs := by
  induction cs with
  | nil => simp [horner]
  | cons c cs ih =>
    simp only [List.map_cons, horner, ih]
    rw [mul_add, mul_left_comm x a]

theorem list_in_subring (O : Subring K) (cs : List K) (h : ∀ c ∈ cs, c ∈ O) :
    ∃ l : List O, l.map O.subtype = cs := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨l, hl⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨⟨c, h c (by simp)⟩ :: l, ?_⟩
    exact congrArg (List.cons c) hl

variable [Fintype ι]

/-- The untested places need only coefficient and base membership. -/
theorem lift_integral_terms (O : Subring K) (cs : ι → List K) (b : ι → K)
    (hc : ∀ i, ∀ c ∈ cs i, c ∈ O) (hb : ∀ i, b i ∈ O) :
    ∃ (a : ι → List O) (u : ι → O), ∀ n,
      expSum cs b n = expSum (fun i => (a i).map O.subtype) (fun i => O.subtype (u i)) n := by
  let h := fun i => list_in_subring O (cs i) (hc i)
  refine ⟨fun i => Classical.choose (h i), fun i => ⟨b i, hb i⟩, ?_⟩
  have he : (fun i => (Classical.choose (h i)).map O.subtype) = cs :=
    funext fun i => Classical.choose_spec (h i)
  intro n
  exact congrArg (fun f => expSum f b n) he.symm

/-- Relations between the finite coefficient lists suffice to identify the
    fraction at every index, including all initial zeros. -/
theorem cleared_terms (O : Subring K) (d : O) (hd : d ≠ 0)
    (cs : ι → List K) (b : ι → K) (a : ι → List O) (u : ι → O)
    (ha : ∀ i, (a i).map O.subtype = (cs i).map (fun c => O.subtype d * c))
    (hu : ∀ i, O.subtype (u i) = b i) (n : ℕ) :
    expSum cs b n = O.subtype (expSum a u n) / O.subtype d := by
  have hd' : O.subtype d ≠ 0 := fun h => hd (Subtype.ext h)
  rw [eq_div_iff hd', ← expSum_map, expSum, expSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha, hu, horner_scale, mul_comm _ (O.subtype d), mul_assoc]

end Q474.Decision
