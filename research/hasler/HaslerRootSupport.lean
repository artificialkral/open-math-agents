import HaslerRootCofactor

namespace HaslerRootSupport

open private order_test from HaslerOrderInterface

private theorem reject {k q d : ℕ} (hq : q ∣ k^4-1)
    (hd : (2 : ZMod q)^d = 1) (hw : (2 : ZMod q)^(k%d) ≠ 1)
    (h : k^4-1 ∣ 2^k-1) : False :=
  hw ((pow_eq_pow_of_modEq (Nat.mod_modEq k d) hd).trans
    (orderOf_dvd_iff_pow_eq_one.mp ((order_test _ _).mpr (hq.trans h))))

/-- Uniform finiteness when all but one prime dividing the predecessor of
the root come from a fixed finite set. The exceptional prime is unrestricted. -/
theorem bounded_root {s j r q e : ℕ} (S : Finset ℕ) (hs : 1 < s) (hj : 0 < j)
    (hq : q.Prime) (he : 0 < e) (hr : s-1 = r*q^e)
    (hS : r.primeFactors ⊆ S) (h : (s^j)^4-1 ∣ 2^(s^j)-1) :
    let B := ∏ p ∈ S, 2^(p-1)
    s ≤ B*(2^((B+1)^j)-1)+1 := by
  let B : ℕ := ∏ p ∈ S, 2^(p-1)
  change s ≤ B*(2^((B+1)^j)-1)+1
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
  have hrbig : r ∣ (s^j)^4-1 := (show r ∣ s-1 from hr ▸ dvd_mul_right _ _).trans
    ((Nat.sub_one_dvd_pow_sub_one s j).trans (Nat.sub_one_dvd_pow_sub_one _ 4))
  have hrle : r ≤ B := by
    calc
      r = _ := Nat.prod_primeFactors_pow_factorization hr0
      _ ≤ ∏ p ∈ r.primeFactors, 2^(p-1) := by
        apply Finset.prod_le_prod
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hp0 := (hprime.dvd_iff_one_le_factorization hr0).mp (Nat.dvd_of_mem_primeFactors hp)
        have hf := HaslerPartial.hasler_prime_power_fermat (one_lt_pow₀ hs hj.ne') hprime hp0
          ((Nat.ordProj_dvd r p).trans hrbig) h
        have hpos : 1 < (2:ℕ)^(p-1) := one_lt_pow₀ (by decide) (by have := hprime.two_le; omega)
        have hh := Nat.le_of_dvd (by omega : 0 < 2^(p-1)-1) hf
        exact hh.trans (Nat.sub_le _ _)
      _ ≤ B := Finset.prod_le_prod_of_subset_of_one_le hS (fun p _ _ => Nat.one_le_pow _ _ (by decide))
  have hsmall := HaslerRootCofactor.root_cofactor hs hj hq he hr h
  have hpow : 1 < (2:ℕ)^((r+1)^j) := one_lt_pow₀ (by decide) (pow_ne_zero _ (by omega))
  have hleft := Nat.le_of_dvd (by omega : 0 < 2^((r+1)^j)-1) hsmall
  have hright := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (Nat.pow_le_pow_left (Nat.add_le_add_right hrle 1) j)
  have hh := Nat.mul_le_mul hrle (hleft.trans (Nat.sub_le_sub_right hright 1))
  omega

/-- Complete square classification for two prime-power blocks in s-1
when one block is supported at 3 and both blocks occur. -/
theorem classify_three_block {s i q e : ℕ} (hs : 1 < s) (hi : 0 < i)
    (hq : q.Prime) (he : 0 < e) (hr : s-1 = 3^i*q^e)
    (h : (s^2)^4-1 ∣ 2^(s^2)-1) : s^2 = 256 := by
  have hrbig := (Nat.sub_one_dvd_pow_sub_one s 2).trans (Nat.sub_one_dvd_pow_sub_one _ 4)
  have h9 := (HaslerPartial.hasler_small_square_exclusions (one_lt_pow₀ hs (by decide : 2 ≠ 0)) h).1
  have hi1 : i = 1 := by
    by_contra hn
    apply h9
    exact (pow_dvd_pow 3 (by omega : 2 ≤ i)).trans ((show 3^i ∣ s-1 from hr ▸ dvd_mul_right _ _).trans hrbig)
  subst i
  change s-1 = 3*q^e at hr
  have hd := HaslerRootCofactor.root_cofactor hs (by decide : 0 < 2) hq he hr h
  change q^e ∣ 65535 at hd
  have hprod : q ∣ 3*(5*(17*257)) := (dvd_pow_self q he.ne').trans hd
  have hmem : q = 3 ∨ q = 5 ∨ q = 17 ∨ q = 257 := by
    rcases hq.dvd_mul.mp hprod with h3 | rest
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3)
    rcases hq.dvd_mul.mp rest with h5 | rest
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5))
    rcases hq.dvd_mul.mp rest with h17 | h257
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h17)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h257)))
  have he1 : e = 1 := by
    by_contra hn
    have hsq := (pow_dvd_pow q (by omega : 2 ≤ e)).trans hd
    rcases hmem with rfl|rfl|rfl|rfl <;> revert hsq <;> decide
  subst e
  rw [pow_one] at hr
  rcases hmem with rfl|rfl|rfl|rfl
  · have : s = 10 := by omega
    subst s; exact (reject (q := 73) (d := 9) (by decide) (by decide) (by decide) h).elim
  · have : s = 16 := by omega
    subst s; decide
  · have : s = 52 := by omega
    subst s; exact (reject (q := 89) (d := 11) (by decide) (by decide) (by decide) h).elim
  · have : s = 772 := by omega
    subst s; exact (reject (q := 13) (d := 12) (by decide) (by decide) (by decide) h).elim

end HaslerRootSupport
#print axioms HaslerRootSupport.bounded_root
#print axioms HaslerRootSupport.classify_three_block
