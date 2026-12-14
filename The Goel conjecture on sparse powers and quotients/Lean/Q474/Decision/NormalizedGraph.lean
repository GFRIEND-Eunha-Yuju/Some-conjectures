import Q474.Decision.TargetFirst

/-! Eliminate the auxiliary target coordinates of a graph on a standard
projective patch. All new equations involve just the source variables and
the normalized homogeneous coordinates. -/

namespace Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective MvPolynomial
noncomputable section
variable {K F : Type} [Field K] [Field F] {n r m : ℕ}

def graphVars (n : ℕ) (t : Fin r → MvPolynomial (Fin m) K) :
    Fin n ⊕ Fin r → MvPolynomial (Fin n ⊕ Fin m) K :=
  Sum.elim (fun i => X (Sum.inl i)) (fun i => rename Sum.inr (t i))

def normalizedGraph (j : Fin m)
    (t : Fin r → MvPolynomial (Fin m) K) (u : Fin m → MvPolynomial (Fin r) K)
    (ps : List (MvPolynomial (Fin n ⊕ Fin r) K)) :
    List (MvPolynomial (Fin n ⊕ Fin m) K) :=
  (X (Sum.inr j) - 1) ::
    (ps.map (fun p => bind₁ (graphVars n t) p) ++
      List.ofFn (fun i => X (Sum.inr i) - rename Sum.inr (bind₁ t (u i))))

theorem effective_normalizedGraph :
    Can (ALL (K : Type) [Field K] [ERep K], fieldOps K ⟶ₑ
      INPUT (n r m : ℕ) (j : Fin m) (t : Fin r → MvPolynomial (Fin m) K)
        (u : Fin m → MvPolynomial (Fin r) K)
        (ps : List (MvPolynomial (Fin n ⊕ Fin r) K)), getE (normalizedGraph j t u ps)) := by
  eff_intro' K n r m j t u ps
  unfold normalizedGraph graphVars
  eff

private theorem subst_eval {σ τ : Type} (e : K →+* F) (v : τ → F)
    (t : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    eval₂ e v (bind₁ t p) = eval₂ e (fun i => eval₂ e v (t i)) p :=
  eval₂Hom_bind₁ e v t p

private theorem sub_eval {σ : Type} (e : K →+* F) (v : σ → F)
    (p q : MvPolynomial σ K) :
    eval₂ e v (p - q) = eval₂ e v p - eval₂ e v q :=
  map_sub (eval₂Hom e v) p q

private theorem all_ofFn {α : Type} (p : Fin m → α) (P : α → Prop) :
    (∀ x ∈ List.ofFn p, P x) ↔ ∀ i, P (p i) := by
  refine ⟨fun h i => h _ ((List.mem_ofFn' _ _).mpr ⟨i,rfl⟩), ?_⟩
  intro h x hx
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hx
  exact h i

theorem normalizedGraph_iff (j : Fin m)
    (t : Fin r → MvPolynomial (Fin m) K) (u : Fin m → MvPolynomial (Fin r) K)
    (ps : List (MvPolynomial (Fin n ⊕ Fin r) K)) (e : K →+* F)
    (x : Fin n → F) (w : Fin m → F) :
    (∀ p ∈ normalizedGraph j t u ps, eval₂ e (Sum.elim x w) p = 0) ↔
      w j = 1 ∧
      (∀ p ∈ ps, eval₂ e (Sum.elim x (fun i => eval₂ e w (t i))) p = 0) ∧
      w = fun i => eval₂ e (fun k => eval₂ e w (t k)) (u i) := by
  have ht : (fun i => eval₂ e (Sum.elim x w) (graphVars n t i)) =
      Sum.elim x (fun i => eval₂ e w (t i)) := by
    funext i
    cases i <;> simp [graphVars,eval₂_rename]
  rw [normalizedGraph,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    all_ofFn]
  simp only [sub_eval,eval₂_X,eval₂_one,Sum.elim_inr,sub_eq_zero,subst_eval,ht,
    eval₂_rename,Sum.elim_comp_inr,funext_iff]

end
end Q474.Decision.FieldCode
