import Q475.Variety

noncomputable section
namespace Q475

variable {n : ℕ} (V : Set (Point n)) (c : Fin n → ℂ)

/-- Translation by the inverse of the exponential graph point of c. -/
def translateV : Set (Point n) :=
  (fun p : Point n => (p.1 - c, p.2 / (fun i => Complex.exp (c i)))) '' V

theorem translateV_graph_iff (x : Fin n → ℂ) :
    graph x ∈ translateV V c ↔ graph (x + c) ∈ V := by
  constructor
  · rintro ⟨⟨y, z⟩, hp, he⟩
    have hy : y - c = x := congrArg Prod.fst he
    have hz : z / (fun i => Complex.exp (c i)) = fun i => Complex.exp (x i) :=
      congrArg Prod.snd he
    have eq : (y, z) = graph (x + c) := by
      refine Prod.ext (sub_eq_iff_eq_add.mp hy) ?_
      funext i
      change z i = Complex.exp (x i + c i)
      rw [Complex.exp_add]
      exact (div_eq_iff (Complex.exp_ne_zero _)).mp (congrFun hz i)
    rw [← eq]
    exact hp
  · intro hx
    refine ⟨graph (x + c), hx, Prod.ext (add_sub_cancel_right x c) ?_⟩
    funext i
    change Complex.exp (x i + c i) / Complex.exp (c i) = Complex.exp (x i)
    rw [Complex.exp_add, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

def translatePoint (p : V) : translateV V c :=
  ⟨(p.val.1 - c, p.val.2 / (fun i => Complex.exp (c i))), p.val, p.property, rfl⟩

private theorem translateCharacter (u : Fin n → ℤ) (p : V) :
    character u (translatePoint V c p).val.2 =
      character u p.val.2 / character u (fun i => Complex.exp (c i)) := by
  simp only [translatePoint, character, Pi.div_apply, div_zpow, Finset.prod_div_distrib]

theorem translateV_free (h : MultFree V) : MultFree (translateV V c) := by
  intro u hu a
  have hn : character u (fun i => Complex.exp (c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Complex.exp_ne_zero _)
  obtain ⟨p, hp⟩ := h u hu (a * character u (fun i => Complex.exp (c i)))
  refine ⟨translatePoint V c p, ?_⟩
  rw [translateCharacter, ne_eq, div_eq_iff hn]
  exact hp

def translatePull : (translateV V c → ℂ) →ₐ[ℂ] (V → ℂ) where
  toFun f := f ∘ translatePoint V c
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem translatePull_injective : Function.Injective (translatePull V c) := by
  intro f g he
  funext q
  rcases q with ⟨_, p, hp, rfl⟩
  exact congrFun he (⟨p, hp⟩ : V)

theorem translatePull_mem (f : translateV V c → ℂ) (hf : f ∈ coord (translateV V c)) :
    translatePull V c f ∈ coord V := by
  suffices coord (translateV V c) ≤ (coord V).comap (translatePull V c) from this hf
  apply Algebra.adjoin_le
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨u, rfl⟩)
  · have hx : (fun p : V => p.val.1 i) ∈ coord V :=
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
    exact (coord V).sub_mem hx ((coord V).algebraMap_mem (c i))
  · have hy : (fun p : V => p.val.2 i) ∈ coord V :=
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    change (fun p : V => p.val.2 i / Complex.exp (c i)) ∈ coord V
    simp only [div_eq_mul_inv]
    exact (coord V).mul_mem hy ((coord V).algebraMap_mem (Complex.exp (c i))⁻¹)
  · have hu : (fun p : V => character u p.val.2) ∈ coord V :=
      Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)
    change (fun p : V => character u (translatePoint V c p).val.2) ∈ coord V
    simp only [translateCharacter, div_eq_mul_inv]
    exact (coord V).mul_mem hu
      ((coord V).algebraMap_mem (character u (fun i => Complex.exp (c i)))⁻¹)

theorem translateV_irred (h : Irred V) : Irred (translateV V c) := by
  refine ⟨h.1.image _, ?_⟩
  intro f g hf hg hfn hgn he
  have hn (a : translateV V c → ℂ) (ha : a ≠ 0) : translatePull V c a ≠ 0 :=
    fun e => ha (translatePull_injective V c (e.trans (map_zero (translatePull V c)).symm))
  apply h.2 _ _ (translatePull_mem V c f hf) (translatePull_mem V c g hg) (hn f hfn) (hn g hgn)
  rw [← map_mul, he, map_zero]

theorem translateV_dim (h : DimLE V n) : DimLE (translateV V c) n := by
  intro f hf hi
  exact h (translatePull V c ∘ f) (fun i => translatePull_mem V c _ (hf i))
    (hi.map' (translatePull_injective V c))

end Q475
