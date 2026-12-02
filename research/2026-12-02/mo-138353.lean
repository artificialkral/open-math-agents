import Mathlib
import OMAStatements.S_mo_138353

namespace OMA

open S_mo_138353

private theorem span_upto_mono {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ)
    {k j : ℕ} (h : k ≤ j) : span_upto M k ≤ span_upto M j := by
  apply Submodule.span_mono
  rintro _ ⟨l, hpos, hl, rfl⟩
  exact ⟨l, hpos, hl.trans h, rfl⟩

private theorem mul_mem_span_upto_succ {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ)
    (k : ℕ) (i : Fin n) {P : Matrix (Fin D) (Fin D) ℂ} (hP : P ∈ span_upto M k) :
    M i * P ∈ span_upto M (k + 1) := by
  refine Submodule.span_induction (R := ℂ)
    (p := fun x _ => M i * x ∈ span_upto M (k + 1)) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨l, hpos, hl, rfl⟩
    apply Submodule.subset_span
    refine ⟨i :: l, by simp, ?_, by simp⟩
    simpa using Nat.succ_le_succ hl
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact (span_upto M (k + 1)).add_mem hx hy
  · intro a x _ hx
    rw [mul_smul_comm]
    exact (span_upto M (k + 1)).smul_mem a hx

/-- Ian Morris's dimension argument, in MathOverflow comment 644644 on question 138353. -/
theorem solution : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  classical
  let S := span_upto M
  have stable : ∃ k ≤ D ^ 2, S k = S (k + 1) := by
    by_contra! contra
    have growth : ∀ k ≤ D ^ 2 + 1, k ≤ Module.finrank ℂ (S k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have hle : S k ≤ S (k + 1) := span_upto_mono M (Nat.le_succ k)
        have hlt : S k < S (k + 1) := lt_of_le_of_ne hle (contra k (by omega))
        have hdim := Submodule.finrank_lt_finrank_of_lt hlt
        have hind := ih (by omega)
        omega
    have hdim := Submodule.finrank_le (S (D ^ 2 + 1))
    simp only [Module.finrank_matrix, Fintype.card_fin, ← pow_two, Module.finrank_self,
      mul_one] at hdim
    have impossible := growth (D ^ 2 + 1) (le_refl _)
    omega
  obtain ⟨k, hk, hstable⟩ := stable
  refine span_upto_mono M hk ?_
  revert hl
  induction l with
  | nil => simp
  | cons i l ih =>
    intro _
    change ((i :: l).map M).prod ∈ S k
    rw [hstable]
    cases l with
    | nil => exact Submodule.subset_span ⟨[i], by simp, by simp, rfl⟩
    | cons j l => simpa only [List.map_cons, List.prod_cons] using
        mul_mem_span_upto_succ M k i (ih (by simp))

end OMA

#print axioms OMA.solution
