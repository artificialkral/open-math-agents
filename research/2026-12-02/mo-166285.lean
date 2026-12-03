import OMAStatements.S_mo_166285

open Filter
open scoped Topology

namespace OMA

open S_mo_166285

private theorem radius_admissible (a : ℕ → ℝ) (n k : ℕ) (hk : n < k) :
    |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1 := by
  classical
  let s := (Finset.range (n + 1)).filter fun (r : ℕ) =>
    ∀ j > n, |a j| * (2 * (r : ℝ)) ^ j ≤ 1
  have hzero : (0 : ℕ) ∈ s := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ n), ?_⟩
    intro j hj
    have hn : j ≠ 0 := by omega
    simp [zero_pow hn]
  have hm : s.sup id ∈ id '' (s : Set ℕ) := Finset.sup_mem_of_nonempty ⟨0, hzero⟩
  obtain ⟨r, hr, hres⟩ := hm
  change r = radius a n at hres
  subst r
  exact (Finset.mem_filter.1 hr).2 k hk

private theorem tendsto_radius (a : ℕ → ℝ)
    (ha : ∀ x : ℝ, Summable fun k => a k * x ^ k) :
    Tendsto (fun n => (radius a n : ℝ)) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro x
  obtain ⟨r : ℕ, hr⟩ := exists_nat_ge x
  have hpos : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
  have hzero := (ha (2 * (r : ℝ))).tendsto_atTop_zero.norm
  have hsmall : ∀ᶠ k in atTop, |a k| * (2 * (r : ℝ)) ^ k ≤ 1 := by
    have ht : ∀ᶠ k in atTop, ‖a k * (2 * (r : ℝ)) ^ k‖ < 1 :=
      (tendsto_order.1 (by simpa only [norm_zero] using hzero)).2 1 (by norm_num)
    filter_upwards [ht] with k hk
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hpos] using hk.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  filter_upwards [eventually_ge_atTop (max N r)] with n hn
  have hmem : r ∈ (Finset.range (n + 1)).filter (fun (t : ℕ) =>
      ∀ j > n, |a j| * (2 * (t : ℝ)) ^ j ≤ 1) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    exact fun j hj => hN j (by omega)
  have hle : r ≤ radius a n := Finset.le_sup (f := id) hmem
  exact hr.trans (by exact_mod_cast hle)

private theorem norm_term_le (a : ℕ → ℝ) (n k : ℕ) (hk : n < k) :
    ‖a k * (radius a n : ℝ) ^ k‖ ≤ (1 / 2 : ℝ) ^ k := by
  let r : ℝ := radius a n
  have hr : 0 ≤ r := Nat.cast_nonneg _
  change ‖a k * r ^ k‖ ≤ _
  calc
    ‖a k * r ^ k‖ = |a k| * r ^ k := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr]
    _ = (|a k| * (2 * r) ^ k) * (1 / 2 : ℝ) ^ k := by
      rw [mul_assoc, ← mul_pow, show 2 * r * (1 / 2) = r by ring]
    _ ≤ 1 * (1 / 2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (radius_admissible a n k hk) (by positivity)
    _ = (1 / 2 : ℝ) ^ k := one_mul _

private noncomputable def remainder (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, a (k + (n + 1)) * (radius a n : ℝ) ^ (k + (n + 1))

private theorem norm_remainder_le (a : ℕ → ℝ) (n : ℕ) :
    ‖remainder a n‖ ≤ (1 / 2 : ℝ) ^ n := by
  have hsum : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + (n + 1))) ((1 / 2 : ℝ) ^ n) := by
    have heq : 2 * (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
    simpa only [← pow_add, heq] using hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ (n + 1))
  exact tsum_of_norm_bounded hsum (fun k => norm_term_le a n _ (by omega))

theorem solution : type_of% @OMA.S_mo_166285.main := by
  intro a L ha hlimit
  have hfull := hlimit.comp (tendsto_radius a ha)
  have herr : Tendsto (remainder a) atTop (𝓝 0) :=
    squeeze_zero_norm (norm_remainder_le a)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have heq (n : ℕ) : approximation a n =
      (∑' k, a k * (radius a n : ℝ) ^ k) - remainder a n := by
    exact eq_sub_of_add_eq ((ha (radius a n : ℝ)).sum_add_tsum_nat_add (n + 1))
  simpa only [Function.comp_apply, sub_zero, ← heq] using hfull.sub herr

end OMA

#print axioms OMA.solution
