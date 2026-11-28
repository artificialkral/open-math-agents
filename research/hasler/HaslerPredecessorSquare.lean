import HaslerQuadraticGap

namespace HaslerPartial

/-- Below the cubic threshold the two factors of the predecessor differ
by two when the square of the progression modulus divides k. -/
theorem predecessor_square_or_cubic_gap {k q M : ℕ} (hk : 1 < k)
    (hq : 1 < q) (hM : 0 < M) (hMk : M^2 ∣ k) (hMq : M ∣ q-1)
    (hqd : q ∣ k-1) : k = (q-1)^2 ∨ M^3 ≤ k := by
  obtain ⟨s, hs⟩ := hMk
  obtain ⟨r, hr⟩ := hqd
  obtain ⟨u, hu⟩ := hMq
  have hq' : q = M*u+1 := by omega
  have hk' : k = q*r+1 := by omega
  have hMdk : M ∣ k := ⟨M*s, by rw [hs]; ring⟩
  have hres : k ≡ r+1 [MOD M] := by
    rw [hk', hq']
    simp [Nat.ModEq, Nat.add_mul, Nat.add_mod, Nat.mul_assoc]
  have hdr : M ∣ r+1 :=
    Nat.modEq_zero_iff_dvd.mp (hres.symm.trans (Nat.modEq_zero_iff_dvd.mpr hMdk))
  obtain ⟨v,hv⟩ := hdr
  have hbal : M*s+u = M*(u*v)+v := by
    apply Nat.eq_of_mul_eq_mul_left hM
    have he : k+M*u = q*(r+1) := by rw [hk', hq']; ring
    rw [hs, hq', hv] at he
    nlinarith only [he]
  have huv : u ≡ v [MOD M] := by
    simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % M) hbal
  have hu1 : 1 ≤ u := by
    by_contra! hn
    simp [show u = 0 by omega] at hq'
    omega
  have hv1 : 1 ≤ v := by
    by_contra! hn
    simp [show v = 0 by omega] at hv
  rcases lt_trichotomy u v with h | he | h
  · right
    have hd := (Nat.modEq_iff_dvd' h.le).mp huv
    have hstep := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    have hbig : M+1 ≤ v := by omega
    have hsmall := Nat.mul_le_mul_left M hu1
    have hlarge := Nat.mul_le_mul_left M hbig
    simp only [Nat.mul_one] at hsmall
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [hx] at hlarge hsmall hq' hv ⊢
    have hqmin : x+2 ≤ q := by omega
    have hrmin : x^2+3*x+1 ≤ r := by nlinarith only [hv,hlarge]
    have hp := Nat.mul_le_mul hqmin hrmin
    nlinarith only [hk',hp,Nat.zero_le x,Nat.zero_le (x^2)]
  · left
    rw [← he] at hv
    have hrq : r+2 = q := by omega
    rw [hk', ← hrq, show r+2-1 = r+1 by omega]
    ring
  · right
    have hd := (Nat.modEq_iff_dvd' h.le).mp huv.symm
    have hstep := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    have hbig : M+1 ≤ u := by omega
    have hlarge := Nat.mul_le_mul_left M hbig
    have hsmall := Nat.mul_le_mul_left M hv1
    simp only [Nat.mul_one] at hsmall
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [hx] at hlarge hsmall hq' hv ⊢
    have hqmin : x^2+3*x+3 ≤ q := by nlinarith only [hq',hlarge]
    have hrmin : x ≤ r := by omega
    have hp := Nat.mul_le_mul hqmin hrmin
    nlinarith only [hk',hp]

/-- A large odd prime power in the predecessor order, whose square also
divides the exponent, forces a prime one greater than the square root of k. -/
theorem predecessor_square_prime_witness {k p e : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hpe : p^e ∣ orderOf (2 : ZMod (k-1))) (hpk : (p^e)^2 ∣ k)
    (hsmall : k < (2*p^e)^3) :
    ∃ q : ℕ, q.Prime ∧ p^e ∣ orderOf (2 : ZMod q) ∧ k = (q-1)^2 := by
  have hc : (k-1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk.le]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨q, hq, hqd, hqo⟩ := prime_order_witness (by omega : 0 < k) hc
    (sub_one_dvd_of_divisibility h) hp he hpe
  have h4 := four_dvd_of_divisibility hk h
  have hq2 : q ≠ 2 := by intro hq2; subst q; omega
  let : Fact q.Prime := ⟨hq⟩
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hcop : (2 : ℕ).Coprime (p^e) :=
    (Nat.coprime_primes Nat.prime_two hp |>.mpr (Ne.symm hp2)).pow_right _
  have htwo : 2 ∣ q-1 := by
    obtain ⟨u,hu⟩ := hq.odd_of_ne_two hq2
    exact ⟨u,by omega⟩
  have hMk : (2*p^e)^2 ∣ k := by
    rw [mul_pow]
    exact ((hcop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd h4 hpk
  have hMq := hcop.mul_dvd_of_dvd_of_dvd htwo (hqo.trans (ZMod.orderOf_dvd_card_sub_one hne))
  exact ⟨q,hq,hqo,(predecessor_square_or_cubic_gap hk hq.one_lt (Nat.mul_pos (by decide) (pow_pos hp.pos e))
    hMk hMq hqd).resolve_right (Nat.not_le_of_lt hsmall)⟩

/-- For every nonsquare solution, a repeated odd prime power in the
exponent satisfies a cubic bound whenever it occurs in the predecessor order. -/
theorem predecessor_cubic_bound_of_nonsquare {k p e : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hpe : p^e ∣ orderOf (2 : ZMod (k-1))) (hpk : (p^e)^2 ∣ k)
    (hns : ¬ IsSquare k) : (2*p^e)^3 ≤ k := by
  by_contra! hlt
  obtain ⟨q, _, _, hq⟩ := predecessor_square_prime_witness hk h hp hp2 he hpe hpk hlt
  exact hns ⟨q-1, by simpa only [pow_two] using hq⟩

/-- The linear successor can pass even with an odd prime in the predecessor
order. Both successors here are prime, so bounds for proper prime divisors
cannot replace the quadratic-successor test in the reduction. -/
theorem quadratic_test_needed_at_36 :
    orderOf (2 : ZMod 35) = 12 ∧ orderOf (2 : ZMod 7) = 3 ∧
    (37 : ℕ).Prime ∧ (1297 : ℕ).Prime ∧
    (2 : ZMod 37)^36 = 1 ∧ (2 : ZMod 1297)^36 = 451 := by
  refine ⟨(orderOf_eq_iff (by decide : 0 < 12)).mpr ⟨by decide, ?_⟩,
    (orderOf_eq_iff (by decide : 0 < 3)).mpr ⟨by decide, ?_⟩,
    by norm_num, by norm_num, by decide, by decide⟩
  all_goals intro i hi hpos; interval_cases i <;> decide

end HaslerPartial

#print axioms HaslerPartial.predecessor_square_or_cubic_gap
#print axioms HaslerPartial.predecessor_square_prime_witness
#print axioms HaslerPartial.predecessor_cubic_bound_of_nonsquare
#print axioms HaslerPartial.quadratic_test_needed_at_36
