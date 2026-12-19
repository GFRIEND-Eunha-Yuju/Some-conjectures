import PositiveFiniteWitness

namespace Q478.External

set_option maxHeartbeats 3000000

private def witnessEquations (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    {n l : ℕ} (v : Bool → Fin n → S) (L : Fin l → S)
    (C : Bool → Fin n → Fin l → Fin l → R) : Prop :=
  ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra R D] (φ : S →ₐ[R] D),
    (fun a => φ (L a)) ≠ 0 ∧
    (∀ s j a, φ (v s j) * φ (L a) =
      ∑ b, algebraMap R D (C s j a b) * φ (L b)) ∧
    (∑ j, φ (v true j) * φ (v false j) = 1) ∧
    ∀ ψ : S →ₐ[R] D, φ ≠ ψ → ∑ j, φ (v true j) * ψ (v false j) = 0

private theorem pad_witness {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {n l N L' : ℕ} (v : Bool → Fin n → S) (L : Fin l → S)
    (C : Bool → Fin n → Fin l → Fin l → R) (h : witnessEquations R S v L C)
    (hn : n ≤ N) (hl : l ≤ L') :
    ∃ (w : Bool → Fin N → S) (M : Fin L' → S)
      (B : Bool → Fin N → Fin L' → Fin L' → R), witnessEquations R S w M B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨fun s => Fin.append (v s) (fun _ => 0), Fin.append L (fun _ => 0),
    fun s => Fin.append (fun j => Fin.append (fun a =>
      Fin.append (C s j a) (fun _ => 0)) (fun _ _ => 0)) (fun _ _ _ => 0), ?_⟩
  intro D _ _ _ φ
  obtain ⟨hne, hmul, hone, hzero⟩ := h D φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    apply hne
    funext a
    simpa using congrFun he (Fin.castAdd t a)
  · intro s j a
    cases j using Fin.addCases <;> cases a using Fin.addCases <;>
      rw [Fin.sum_univ_add] <;> simp [hmul]
  · rw [Fin.sum_univ_add]
    simpa using hone
  · intro ψ hψ
    rw [Fin.sum_univ_add]
    simpa using hzero ψ hψ

theorem positive_uniform_witness {m : ℕ} (R S : Fin m → Type)
    [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)]
    [∀ i, Module.Finite (R i) (S i)] [∀ i, Algebra.FormallyUnramified (R i) (S i)]
    [∀ i, Algebra.EssFiniteType (R i) (S i)] :
    ∃ (n l : ℕ) (v : ∀ i, Bool → Fin n → S i) (L : ∀ i, Fin l → S i)
      (C : ∀ i, Bool → Fin n → Fin l → Fin l → R i),
      ∀ (i : Fin m) (D : Type) [CommRing D] [IsDomain D] [Algebra (R i) D]
        (φ : S i →ₐ[R i] D),
        (fun a => φ (L i a)) ≠ 0 ∧
        (∀ s j a, φ (v i s j) * φ (L i a) =
          ∑ b, algebraMap (R i) D (C i s j a b) * φ (L i b)) ∧
        (∑ j, φ (v i true j) * φ (v i false j) = 1) ∧
        ∀ ψ : S i →ₐ[R i] D, φ ≠ ψ →
          ∑ j, φ (v i true j) * ψ (v i false j) = 0 := by
  choose n l v L C h using fun i => finite_witness (R i) (S i)
  choose w M B hw using fun i => pad_witness (v i) (L i) (C i) (h i)
    (Finset.le_sup (f := n) (Finset.mem_univ i))
    (Finset.le_sup (f := l) (Finset.mem_univ i))
  exact ⟨Finset.univ.sup n, Finset.univ.sup l, w, M, B, hw⟩

#print axioms positive_uniform_witness
end Q478.External
