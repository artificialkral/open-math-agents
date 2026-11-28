import HaslerOddPartSieve

namespace HaslerPrimeOrderSieve
open private order_test from HaslerOrderInterface
open private composite_coprime from HaslerQuadraticGap

/-- Testing small divisors also tests arbitrary powers of every prime with small
order. The coprimality of the modulus and exponent is essential for lifting. -/
theorem smooth_of_tests {k n N v : ℕ} (hk : 0<k) (he : 2∣k) (hc : n.Coprime k)
    (test : ∀ d≤(2^N)^2, d∣n → d∣2^k-1) (hv : v∣n)
    (hs : ∀ q : ℕ, q.Prime → q∣v → q≤N ∨ orderOf (2:ZMod q)≤N) : v∣2^k-1 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q a hq hqa
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp
  have hqv := (dvd_pow_self q ha.ne').trans hqa
  have hqk : ¬q∣k := fun h ↦ hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (hqv.trans hv) h)
  have hqt : ¬q∣2 := fun h ↦ hqk (h.trans he)
  let : Fact q.Prime := ⟨hq⟩
  let D := orderOf (2:ZMod q)
  have hdq : D∣q-1 := ZMod.orderOf_dvd_card_sub_one (fun h ↦
    hqt ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  have hpos := Nat.pos_of_dvd_of_pos hdq (by have := hq.two_le; omega : 0<q-1)
  have hD : D≤N := (hs q hq hqv).elim
    (fun h ↦ (Nat.le_of_dvd (by have := hq.two_le; omega) hdq).trans (by omega)) id
  have hmers : 0<2^D-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1<(2:ℕ)) hpos.ne')
  have hcap : 2^D-1≤2^N := (Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) hD)
  have hqb : q≤2^N := (Nat.le_of_dvd hmers ((order_test q D).mp (dvd_refl D))).trans hcap
  have powers (j : ℕ) (hj : q^j∣v) : q^j∣2^k-1 := by
    induction j with
    | zero => simp
    | succ i ih =>
      have hi := ih ((pow_dvd_pow q (Nat.le_succ i)).trans hj)
      have hib : q^i≤2^N := by
        rcases Nat.eq_zero_or_pos i with rfl|hpos'
        · simpa using (Nat.one_le_pow N 2 (by decide))
        · exact (Nat.le_of_dvd hmers
            (HaslerPartial.prime_power_dvd_mersenne_order hk hq hpos' hqk hi)).trans hcap
      apply test (q^(i+1)) _ (hj.trans hv)
      rw [pow_succ,pow_two]
      exact Nat.mul_le_mul hib hqb
  exact powers a hqa

/-- No fixed finite collection of prime bases or of prime orders suffices for
H2, even when all powers and all their products are checked simultaneously. -/
theorem unbounded_powers (M N H : ℕ) (hM : 0<M) :
    ∃ I t k m : ℕ, let X := 2^(2^I)
      H<I ∧ 2≤I ∧ 1<m ∧ Odd m ∧ m≡1 [MOD M] ∧ k=X*m ∧
      I<t ∧ t≡I [MOD M] ∧ orderOf (2:ZMod (k-1))=2^t ∧ 2^t∣k ∧
      X^4-1∣2^X-1 ∧ (¬∃ a : ℕ,k=2^a) ∧ H<k ∧ k.factorization 2=2^I ∧
      ∀ v, v∣k^4-1 → (∀ q : ℕ, q.Prime → q∣v → q≤N ∨ orderOf (2:ZMod q)≤N) →
        v∣2^k-1 := by
  obtain ⟨I,t,k,m,hH,hI,hm,ho,hr,hk,hit,ht,hd,hdk,hsol,hn,hlarge,hval,_,_,htest⟩ :=
    HaslerOddPartSieve.bounded_divisors M ((2^N)^2) H hM
  have hk1 : 1<k := by
    have hx : 1<2^(2^I) := one_lt_pow₀ (by decide : 1<(2:ℕ)) (pow_ne_zero _ (by decide))
    exact hk ▸ hx.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨I,t,k,m,hH,hI,hm,ho,hr,hk,hit,ht,hd,hdk,hsol,hn,hlarge,hval,
    fun _ hv hs ↦ smooth_of_tests hk1.le ((dvd_pow_self 2 (by omega : t≠0)).trans hdk)
      (composite_coprime hk1) htest hv hs⟩

end HaslerPrimeOrderSieve
#print axioms HaslerPrimeOrderSieve.smooth_of_tests
#print axioms HaslerPrimeOrderSieve.unbounded_powers
