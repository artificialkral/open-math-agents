import HaslerH1RootCofactor
import Mathlib.NumberTheory.LucasLehmer

namespace HaslerH1MersenneOrders

open HaslerLayerSupport
open private root_test from HaslerH1RootDescent
open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap
open private mem_periods from HaslerLayerSupport
open private second from HaslerTwoPeriods

private theorem period {P b : ℕ} (hM : 2^b-1=P) : orderOf (2:ZMod P)=b := by
  apply Nat.dvd_antisymm
  · exact (order_test P b).mpr (by simpa only [hM] using (dvd_refl P))
  · apply (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1<(2:ℕ))).mp
    rw [hM]
    exact (order_test P _).mp (dvd_refl _)

/-- A Mersenne prime in a root predecessor splits off to the first power. With
at most two local orders the full complementary divisor has dyadic order,
including all its prime-power multiplicities. -/
theorem dyadic_complement {s j P b B : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hp : P.Prime) (hM : 2^b-1=P) (he : s-1=P*B) (hr : (periods (s-1)).card≤2) :
    P.Coprime B ∧ B∣2^(2^(b*j))-1 := by
  have hP : P∣s-1 := ⟨B,he⟩
  have hBn : B∣s-1 := he ▸ dvd_mul_left B P
  have hBpos := Nat.pos_of_dvd_of_pos hBn (Nat.sub_pos_of_lt hs)
  have hroot := root_test hs h
  rw [Nat.sub_add_cancel hs.le] at hroot
  have hnotS : ¬P∣s := by
    intro hd
    have hh : P∣(s-1)+1 := by rwa [Nat.sub_add_cancel hs.le]
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hP).mpr hh)
  have hperiod := period hM
  have hnot : ¬P∣B := by
    rintro ⟨c,hc⟩
    have hsquare : P^2∣s-1 := ⟨c,by rw [he,hc];ring⟩
    have hsat := HaslerPartial.prime_power_dvd_mersenne_order (pow_pos (lt_trans Nat.zero_lt_one hs) j)
      hp (by decide : 0<2) (fun hh ↦ hnotS (hp.dvd_of_dvd_pow hh)) (hsquare.trans hroot)
    rw [hperiod,hM] at hsat
    have hh : P*P∣P*1 := by simpa only [pow_two,mul_one] using hsat
    exact hp.not_dvd_one ((mul_dvd_mul_iff_left hp.ne_zero).mp hh)
  refine ⟨hp.coprime_iff_not_dvd.mpr hnot,?_⟩
  have hpow : 2^(b*j)=(P+1)^j := by
    rw [pow_mul,←hM,Nat.sub_add_cancel (Nat.one_le_pow b 2 (by decide))]
  rw [hpow]
  apply HaslerH1RootCofactor.cofactor hs he h
  obtain ⟨d,_,hh⟩ := second (mem_periods (Nat.sub_pos_of_lt hs) hp hP) hr
  have hlocal (q : ℕ) (hq : q.Prime) (hqB : q∣B) : orderOf (2:ZMod q)=d := by
    apply (hh _ (mem_periods (Nat.sub_pos_of_lt hs) hq (hqB.trans hBn))).resolve_left
    intro hsame
    have hqP : q∣P := by
      rw [←hM]
      exact (order_test q b).mp (by simpa only [hsame,hperiod] using (dvd_refl b))
    exact hnot (((Nat.prime_dvd_prime_iff_eq hq hp).mp hqP) ▸ hqB)
  have hres : B ≡ 1 [MOD d] := by
    apply modEq_one_of_prime_divisors hBpos.ne'
    intro q hq hqB
    let : Fact q.Prime := ⟨hq⟩
    have hpwr := orderOf_dvd_iff_pow_eq_one.mp ((order_test q (s^j)).mpr ((hqB.trans hBn).trans hroot))
    have hn : (2:ZMod q)≠0 := by
      intro hh
      rw [hh,zero_pow (pow_ne_zero _ (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hs)))] at hpwr
      exact zero_ne_one hpwr
    rw [←hlocal q hq hqB]
    exact (Nat.modEq_of_dvd' hq.pos (ZMod.orderOf_dvd_card_sub_one hn)).symm
  intro q hq hqB
  rw [hlocal q hq hqB]
  exact (Nat.modEq_iff_dvd' (show 1≤B from hBpos)).mp hres.symm

/-- The two global orders can be recovered exactly. The order at the
complement is a power of two, and the order at the whole predecessor is
the least common multiple of that power with the given Mersenne index. -/
theorem exact_orders {s j P b B : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hp : P.Prime) (hM : 2^b-1=P) (he : s-1=P*B) (hr : (periods (s-1)).card≤2) :
    ∃ u≤b*j, orderOf (2:ZMod B)=2^u ∧ orderOf (2:ZMod (s-1))=b.lcm (2^u) := by
  obtain ⟨hc,hd⟩ := dyadic_complement hs h hp hM he hr
  obtain ⟨u,hu,hB⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((order_test B _).mpr hd)
  refine ⟨u,hu,hB,Nat.dvd_antisymm ?_ ?_⟩
  · apply (order_test (s-1) _).mpr
    rw [he]
    apply hc.mul_dvd_of_dvd_of_dvd
    · exact (order_test P _).mp (by rw [period hM];exact Nat.dvd_lcm_left _ _)
    · exact (order_test B _).mp (by rw [hB];exact Nat.dvd_lcm_right _ _)
  · have hall := (order_test (s-1) _).mp (dvd_refl (orderOf (2:ZMod (s-1))))
    apply Nat.lcm_dvd
    · rw [←period hM]
      exact (order_test P _).mpr ((show P∣s-1 from ⟨B,he⟩).trans hall)
    · rw [←hB]
      exact (order_test B _).mpr ((show B∣s-1 from he ▸ dvd_mul_left B P).trans hall)

/-- Every complete Mersenne divisor of odd index in the root predecessor
has index dividing b. The second Mersenne number can be composite. -/
theorem odd_index {s j P b c : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hp : P.Prime) (hM : 2^b-1=P) (hP : P∣s-1) (hr : (periods (s-1)).card≤2)
    (hc : Odd c) (hdiv : 2^c-1∣s-1) : c∣b := by
  obtain ⟨B,he⟩ := hP
  obtain ⟨u,_,_,hn⟩ := exact_orders hs h hp hM he hr
  have hf := hdiv.trans ((order_test (s-1) _).mp (dvd_refl (orderOf (2:ZMod (s-1)))))
  rw [hn] at hf
  have hidx := (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1<(2:ℕ))).mp hf
  have hm : b.lcm (2^u)∣b*2^u := Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
  exact (hc.coprime_two_right.pow_right u).dvd_of_dvd_mul_right (hidx.trans hm)

/-- Two different Mersenne-prime indices force three distinct local orders
whenever the second index is odd. The first index can be two. -/
theorem two_mersenne_primes {s j b c : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hb : (2^b-1:ℕ).Prime) (hc : (2^c-1:ℕ).Prime) (hbc : b≠c) (hcodd : Odd c)
    (hbd : 2^b-1∣s-1) (hcd : 2^c-1∣s-1) : 3≤(periods (s-1)).card := by
  by_contra hsmall
  have hcb := odd_index hs h hb rfl hbd (by omega) hcodd hcd
  exact hbc ((Nat.prime_dvd_prime_iff_eq (Nat.Prime.of_mersenne hc)
    (Nat.Prime.of_mersenne hb)).mp hcb).symm

#print axioms dyadic_complement
#print axioms exact_orders
#print axioms odd_index
#print axioms two_mersenne_primes

end HaslerH1MersenneOrders
