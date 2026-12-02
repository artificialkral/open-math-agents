import OMAStatements.S_mo_281008

/-!
MathOverflow 281008 asks for a multiplicative tail bound under sampling
without replacement. This proves the negation with the one-draw example
documented in the merged Left to Solve statement, PR #121673 by jaredwilder.
The relative deviation is unrestricted in the target.
-/

open OMA.S_mo_281008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  rintro ⟨c, hc, bound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 : ℝ) (64 / c ^ 2))
  let M : ℝ := m
  have hm₂ : 2 < M := lt_of_le_of_lt (le_max_left _ _) hm
  have hmpos : 0 < M := by linarith
  have hmOne : 1 ≤ M := by linarith
  have hmNat : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ (m : ℝ) from hmOne)
  let i₀ : Fin m := ⟨0, by omega⟩
  let x (i : Fin m) : ℝ := if i = i₀ then 1 else 0
  let ε : ℝ := M - 1
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hx (i : Fin m) : 0 ≤ x i ∧ x i ≤ 1 := by
    by_cases h : i = i₀ <;> simp [x, h]
  have hmean : sampleMean m 1 x = 1 / M := by
    simp [sampleMean, x, M]
  have hgood : ({i₀} : Finset (Fin m)) ∈
      ((Finset.univ : Finset (Fin m)).powersetCard 1).filter
        (fun S => (1 + ε) * sampleMean m 1 x ≤ S.sum x) := by
    refine Finset.mem_filter.mpr ⟨by simp [Finset.mem_powersetCard], ?_⟩
    rw [hmean, Finset.sum_singleton]
    dsimp [ε]
    rw [show 1 + (M - 1) = M by ring, mul_one_div_cancel (ne_of_gt hmpos)]
  have hone : 1 / M ≤ sampleTail m 1 x ε := by
    unfold sampleTail
    rw [Nat.choose_one_right]
    apply (div_le_div_iff_of_pos_right hmpos).mpr
    exact_mod_cast (Finset.card_pos.mpr ⟨{i₀}, hgood⟩)
  let t : ℝ := c * ε ^ 2 * (1 / M)
  have hsmall : M / 2 ≤ ε := by dsimp [ε]; linarith
  have hpow : (M / 2) ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith) hsmall
  have ht : c * M / 4 ≤ t := by
    calc
      c * M / 4 = c * (M / 2) ^ 2 / M := by field_simp [ne_of_gt hmpos]; ring
      _ ≤ c * ε ^ 2 / M := (div_le_div_iff_of_pos_right hmpos).mpr
        (mul_le_mul_of_nonneg_left hpow hc.le)
      _ = t := by dsimp [t]; ring
  have h64 : 64 < M * c ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp
    (lt_of_le_of_lt (le_max_right _ _) hm)
  have hbig : M < (c * M / 8) ^ 2 := by
    nlinarith only [mul_lt_mul_of_pos_left h64 hmpos]
  have hhalf : c * M / 8 ≤ t / 2 := by linarith
  have htpos : 0 ≤ t := (by positivity : 0 ≤ c * M / 4).trans ht
  have hsq : (c * M / 8) ^ 2 ≤ (t / 2) ^ 2 :=
    sq_le_sq' ((neg_nonpos.mpr (div_nonneg htpos (by norm_num))).trans (by positivity)) hhalf
  have he : (t / 2) ^ 2 ≤ Real.exp t := by
    calc
      (t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 := sq_le_sq'
        (by linarith [Real.exp_pos (t / 2)]) (by linarith [Real.add_one_le_exp (t / 2)])
      _ = Real.exp t := by rw [pow_two, ← Real.exp_add, show t / 2 + t / 2 = t by ring]
  have hstrict : Real.exp (-t) < 1 / M := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt hmpos (lt_of_lt_of_le hbig (hsq.trans he))
  have hbound := bound m 1 x (by decide) hmNat hx ε hε
  rw [hmean, show -c * ε ^ 2 * (1 / M) = -t by dsimp [t]; ring] at hbound
  exact (not_lt_of_ge (hone.trans hbound)) hstrict

#print axioms OMA.disproof
