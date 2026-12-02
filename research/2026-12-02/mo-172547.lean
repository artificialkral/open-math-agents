import OMAStatements.S_mo_172547

/-!
For MathOverflow 172547, the constant function on the flat circle gives the counterexample
described in the platform statement added by PR #137834. Its Sobolev norm is one and its
gradient pairing vanishes on the entire test ball. This ball contains the zero function.
-/

open OMA.S_mo_172547

theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, bound⟩
  let u : ℝ → ℝ := fun _ => 1
  have smooth : SmoothPeriodic u := ⟨contDiff_const, fun _ => rfl⟩
  have norm_one : h1 u = 1 := by
    simp [h1, u]
  have dual_zero : dualSize u = 0 := by
    unfold dualSize
    have pairing_values :
        {a : ℝ | ∃ v : ℝ → ℝ, SmoothPeriodic v ∧ h1 v ≤ 1 ∧
          a = |∫ x in (0 : ℝ)..1, deriv u x * deriv v x|} = {0} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, _, _, rfl⟩
        simp [u]
      · rintro rfl
        refine ⟨fun _ => 0, ⟨contDiff_const, fun _ => rfl⟩, ?_, ?_⟩
        · simp [h1]
        · simp [u]
    rw [pairing_values, csSup_singleton]
  exact hC.not_ge (by simpa only [norm_one, dual_zero, mul_one] using bound u smooth)

#print axioms OMA.solution
