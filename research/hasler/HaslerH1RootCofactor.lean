import HaslerH1RootDescent

namespace HaslerH1RootCofactor
open private root_test from HaslerH1RootDescent
open private order_test from HaslerOrderInterface
open private passed successorTests primes prime_list from HaslerTwoPeriodsSmall
open private subproducts mem_subproducts from HaslerSixCofactor

/-- A root predecessor s−1=AB whose B-block passes the Fermat test
at its prime divisors has its full B-block inside a Mersenne divisor
determined by A and j. B need not be squarefree or coprime to A. -/
theorem cofactor {s j A B : ℕ} (hs : 1<s) (he : s-1=A*B)
    (h : (s^j)^4-1∣2^(s^j)-1)
    (hF : ∀ q : ℕ,q.Prime → q∣B → orderOf (2:ZMod q)∣B-1) :
    B∣2^((A+1)^j)-1 := by
  have hN := root_test hs h
  rw [Nat.sub_add_cancel (by omega : 1≤s)] at hN
  have hBN : B∣s-1 := he ▸ dvd_mul_left _ _
  have hB : 0<B := Nat.pos_of_dvd_of_pos hBN (by omega)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q a hq hqa
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp
  have hqB := (dvd_pow_self q ha.ne').trans hqa
  have hqn := hqB.trans hBN
  have hs' : ¬q∣s := by
    intro hh
    have hh' : q∣s-1+1 := by rwa [Nat.sub_add_cancel (by omega : 1≤s)]
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqn).mpr hh')
  have hsat := HaslerPartial.prime_power_dvd_mersenne_order (pow_pos (by omega : 0<s) j)
    hq ha (fun hh ↦ hs' (hq.dvd_of_dvd_pow hh)) ((hqa.trans hBN).trans hN)
  have hc := ((Nat.modEq_of_dvd' hB (hF q hq hqB)).mul_left A).add_right 1
  change A*1+1 ≡ A*B+1 [MOD orderOf (2:ZMod q)] at hc
  rw [mul_one,←he,Nat.sub_add_cancel (by omega : 1≤s)] at hc
  have horder := (order_test q (s^j)).mpr (hqn.trans hN)
  exact hsat.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.modEq_zero_iff_dvd.mp
    ((hc.pow j).trans (Nat.modEq_zero_iff_dvd.mpr horder))))

/-- Every individual prime power in s−1 obeys the cofactor-exponent
bound, whether or not the local orders can be compared. -/
theorem prime_power {s j A q a : ℕ} (hs : 1<s) (hq : q.Prime) (he : s-1=A*q^a)
    (h : (s^j)^4-1∣2^(s^j)-1) : q^a∣2^((A+1)^j)-1 := by
  apply cofactor hs he h
  intro p hp hpd
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpd)
  subst p
  let : Fact q.Prime := ⟨hq⟩
  have hbn : q^a∣s-1 := he ▸ dvd_mul_left _ _
  have hper := (order_test q _).mpr ((hpd.trans hbn).trans (root_test hs h))
  have hn : (2:ZMod q)≠0 := by
    intro hh
    have hw := orderOf_dvd_iff_pow_eq_one.mp hper
    rw [hh,zero_pow (pow_ne_zero _ (Nat.succ_ne_zero _))] at hw
    exact zero_ne_one hw
  exact (ZMod.orderOf_dvd_card_sub_one hn).trans (Nat.sub_one_dvd_pow_sub_one q a)

private def factors : List ℕ := [3,5,17,257,641,65537,6700417]

private theorem rejected_block (B : ℕ) (hB : B ∣ 2^64-1) :
    successorTests ((7*B+1)^2)=false := by
  have hsubset : ∀ q∈factors, q∈primes := by decide
  have hlist : ∀ q∈factors, q.Prime := fun q hh => prime_list (hsubset q hh)
  have hprod : factors.prod = 2^64-1 := by decide
  have hmem : B∈subproducts factors := mem_subproducts factors hlist (hprod.symm ▸ hB)
  have hcert : ∀ b∈subproducts factors,successorTests ((7*b+1)^2)=false := by decide +kernel
  exact hcert B hmem

private theorem passed_successors {k : ℕ} (hk : 1<k) (h : k^4-1∣2^k-1) :
    successorTests k=true := by
  have h4 : 4∣k := HaslerPartial.four_dvd_of_divisibility hk h
  have ht := (HaslerOrderInterface.admissible_iff_three_orders hk ((by decide : 2∣4).trans h4)).mp h
  have h1 : 1<k+1 := Nat.lt_succ_of_le hk.le
  have h2 : 1<k^2+1 := Nat.lt_succ_of_le (Nat.one_le_pow 2 k hk.le)
  simp only [successorTests,Bool.and_eq_true,beq_iff_eq]
  exact ⟨passed h1 ((order_test (k+1) k).mp ht.2.1),
    passed h2 ((order_test (k^2+1) k).mp ht.2.2)⟩

private theorem excluded {s B : ℕ} (hs : 1<s) (he : s-1=7*B) (h : (s^2)^4-1∣2^(s^2)-1)
    (hB : B∣2^64-1) : False := by
  have heq : 7*B+1=s := (congrArg (·+1) he.symm).trans (Nat.sub_add_cancel hs.le)
  have hp : successorTests (s^2)=true := passed_successors (one_lt_pow₀ hs (by decide : (2:ℕ)≠0)) h
  have hf : successorTests (s^2)=false := heq ▸ rejected_block B hB
  exact Bool.noConfusion (hp.symm.trans hf)
/-- The entire square family with s−1=7B and a B-block satisfying
the local Fermat tests is impossible. No size condition on B is needed. -/
theorem seven_block {s B : ℕ} (hs : 1<s) (he : s-1=7*B)
    (hF : ∀ q : ℕ,q.Prime → q∣B → orderOf (2:ZMod q)∣B-1) : ¬(s^2)^4-1∣2^(s^2)-1 := by
  intro h
  exact excluded hs he h (cofactor hs he h hF)

theorem seven_prime_power (q a : ℕ) (hq : q.Prime) :
    ¬ (((7*q^a+1)^2)^4-1 ∣ 2^((7*q^a+1)^2)-1) := by
  intro h
  have hs : 1<7*q^a+1 := by have hh := Nat.mul_pos (by decide : 0<7) (pow_pos hq.pos a);omega
  have he : 7*q^a+1-1=7*q^a := Nat.add_sub_cancel _ _
  exact excluded hs he h (prime_power hs hq he h)

#print axioms cofactor
#print axioms prime_power
#print axioms seven_block
#print axioms seven_prime_power
end HaslerH1RootCofactor
