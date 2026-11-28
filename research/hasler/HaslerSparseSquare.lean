import HaslerRootSupport
import HaslerPredecessorSquare

namespace HaslerSparseSquare

/-- If 3 divides the predecessor of the root and there are at most two
distinct primes there, the square is completely classified. -/
theorem classify {s : ℕ} (hs : 1 < s) (h3 : 3 ∣ s-1)
    (hcard : (s-1).primeFactors.card ≤ 2) (h : (s^2)^4-1 ∣ 2^(s^2)-1) :
    s^2 = 16 ∨ s^2 = 256 := by
  obtain ⟨r,hr⟩ := h3
  have hr0 : r ≠ 0 := by rintro rfl; omega
  by_cases hr1 : r = 1
  · have : s = 4 := by omega
    exact Or.inl (this ▸ rfl)
  have h9 := (HaslerPartial.hasler_small_square_exclusions (one_lt_pow₀ hs (by decide : 2 ≠ 0)) h).1
  have hn : 3 ∉ r.primeFactors := by
    intro hmem
    have hh := Nat.dvd_of_mem_primeFactors hmem
    have hd : 9 ∣ s-1 := hr ▸ Nat.mul_dvd_mul_left 3 hh
    exact h9 (hd.trans ((Nat.sub_one_dvd_pow_sub_one s 2).trans (Nat.sub_one_dvd_pow_sub_one _ 4)))
  rw [hr,Nat.primeFactors_mul (by decide) hr0, Nat.Prime.primeFactors Nat.prime_three,
    Finset.singleton_union, Finset.card_insert_of_notMem hn] at hcard
  obtain ⟨q,hq,hqr⟩ := Nat.exists_prime_and_dvd hr1
  have he := Nat.eq_prime_pow_of_unique_prime_dvd hr0 (p := q) (by
    intro p hp hpr
    exact (Finset.card_le_one_iff.mp (show r.primeFactors.card ≤ 1 by omega)) (hp.mem_primeFactors hpr hr0) (hq.mem_primeFactors hqr hr0))
  have hpos : 0 < r.primeFactorsList.length := by
    by_contra! hz; rw [show r.primeFactorsList.length = 0 by omega,pow_zero] at he
    exact hr1 he
  apply Or.inr
  exact HaslerRootSupport.classify_three_block hs (by decide : 0 < 1) hq hpos
    (hr.trans (congrArg (3*·) he)) h

/-- A failure of the cubic bound requires a square whose root is either
divisible by 3 or has at least three distinct primes in its predecessor. -/
theorem cubic_exception {k p e : ℕ} (hk : 1 < k) (h : k^4-1 ∣ 2^k-1)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) (hpe : p^e ∣ orderOf (2 : ZMod (k-1)))
    (hpk : (p^e)^2 ∣ k) (hsmall : k < (2*p^e)^3) :
    ∃ s : ℕ, k = s^2 ∧ (s+1).Prime ∧ (3 ∣ s ∨ 3 ≤ (s-1).primeFactors.card) := by
  obtain ⟨q,hq,_,hks⟩ :=
    HaslerPartial.predecessor_square_prime_witness hk h hp hp2 he hpe hpk hsmall
  let s := q-1
  change k = s^2 at hks
  have hsq : s+1 = q := Nat.sub_add_cancel hq.pos
  have hs : 1 < s := by
    by_contra! hh
    have hle := Nat.pow_le_pow_left hh 2
    omega
  refine ⟨s,hks,hsq ▸ hq,?_⟩
  by_contra! hh
  have hpdk := (dvd_pow_self p he.ne').trans ((dvd_pow_self (p^e) (by decide : 2 ≠ 0)).trans hpk)
  have hq3 : ¬ 3 ∣ q := by
    intro hhq
    have hqeq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hhq
    have hs2 : s = 2 := by omega
    have hp4 : p ∣ 2^2 := by simpa only [hks,hs2] using hpdk
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp4))
  have h3 : 3 ∣ s-1 := by omega
  rcases classify hs h3 (by omega) (hks ▸ h) with ha|hb
  · have hp16 : p ∣ 2^4 := by rw [show (2:ℕ)^4 = 16 by decide, ← ha, ← hks]; exact hpdk
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp16))
  · have hp256 : p ∣ 2^8 := by rw [show (2:ℕ)^8 = 256 by decide, ← hb, ← hks]; exact hpdk
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp256))

end HaslerSparseSquare
#print axioms HaslerSparseSquare.classify
#print axioms HaslerSparseSquare.cubic_exception
