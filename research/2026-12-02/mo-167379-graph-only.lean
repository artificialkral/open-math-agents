import Mathlib

open Matrix

namespace GraphOnlySupport

/-- The starting support pattern can come from real matrices with different reachable supports.
Here both matrices have full support, and only the second can be sent to diagonal support. -/
theorem sameSupport_differentReachability :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, A i j ≠ 0 ↔ B i j ≠ 0) ∧
      (¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧
        ∀ i j, i = j ↔ (P * A) i j ≠ 0) ∧
      (∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧
        ∀ i j, i = j ↔ (P * B) i j ≠ 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -(1 / 2)]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B]
  · rintro ⟨P, _, hP⟩
    have hcolumns : (P * A) 0 0 = (P * A) 0 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, A]
    have hdiag : (P * A) 0 0 ≠ 0 := (hP 0 0).mp rfl
    exact (by decide : (0 : Fin 2) ≠ 1) ((hP 0 1).mpr (hcolumns ▸ hdiag))
  · have hCB : C * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, B, C]
    have hBC : B * C = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, B, C]
    refine ⟨C, ⟨⟨C, B, hCB, hBC⟩, rfl⟩, ?_⟩
    intro i j
    rw [hCB, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]

end GraphOnlySupport

#print axioms GraphOnlySupport.sameSupport_differentReachability
