import HaslerH1RootCofactor

namespace HaslerH1SevenOrders

open HaslerLayerSupport
open private root_test from HaslerH1RootDescent
open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap
open private mem_periods from HaslerLayerSupport
open private second from HaslerTwoPeriods

/-- Seven can occur only to the first power in the predecessor of a Hasler root. -/
theorem seven_once {s j : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (h7 : 7∣s-1) : ¬49∣s-1 := by
  have hp : Nat.Prime 7 := by decide
  have hroot := root_test hs h
  rw [Nat.sub_add_cancel hs.le] at hroot
  have hn : ¬7∣s := by
    intro hds
    have hh : 7∣(s-1)+1 := by rwa [Nat.sub_add_cancel hs.le]
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right h7).mpr hh)
  have hperiod : orderOf (2:ZMod 7)∣3 := (order_test 7 3).mpr (by decide)
  intro h49
  have hsat := HaslerPartial.prime_power_dvd_mersenne_order (pow_pos (lt_trans Nat.zero_lt_one hs) j)
    hp (by decide : 0<2) (fun hh ↦ hn (hp.dvd_of_dvd_pow hh)) (h49.trans hroot)
  exact (by decide : ¬49 ∣ 2^3-1) (hsat.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hperiod))

/-- Removing seven leaves two prime divisors having different local orders.
The exponent and number of prime factors of the complementary block are unrestricted. -/
theorem different_orders_in_cofactor {s B : ℕ} (hs : 1<s) (he : s-1=7*B)
    (h : (s^2)^4-1∣2^(s^2)-1) :
    ∃ q r : ℕ, q.Prime ∧ q∣B ∧ r.Prime ∧ r∣B ∧ orderOf (2:ZMod q)≠orderOf (2:ZMod r) := by
  have hBn : B∣s-1 := he ▸ dvd_mul_left B 7
  have hBpos := Nat.pos_of_dvd_of_pos hBn (Nat.sub_pos_of_lt hs)
  have hroot := root_test hs h
  rw [Nat.sub_add_cancel hs.le] at hroot
  by_contra hall
  refine HaslerH1RootCofactor.seven_block hs he ?_ h
  intro q hq hqB
  apply (Nat.modEq_iff_dvd' (show 1≤B from hBpos)).mp
  apply Nat.ModEq.symm
  apply modEq_one_of_prime_divisors hBpos.ne'
  intro r hr hrB
  let : Fact r.Prime := ⟨hr⟩
  have hqr : orderOf (2:ZMod q) = orderOf (2:ZMod r) := by
    by_contra hdiff
    exact hall ⟨q,r,hq,hqB,hr,hrB,hdiff⟩
  have hpow := orderOf_dvd_iff_pow_eq_one.mp ((order_test r (s^2)).mpr ((hrB.trans hBn).trans hroot))
  have hn : (2:ZMod r)≠0 := by
    intro hh
    rw [hh,zero_pow (pow_ne_zero _ (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hs)))] at hpow
    exact zero_ne_one hpow
  rw [hqr]
  exact (Nat.modEq_of_dvd' hr.pos (ZMod.orderOf_dvd_card_sub_one hn)).symm

/-- Every Hasler square with seven in its root predecessor has at least
three distinct prime-modulus orders there, including when they are incomparable. -/
theorem three_orders {s : ℕ} (hs : 1<s) (h : (s^2)^4-1∣2^(s^2)-1)
    (h7 : 7∣s-1) : 3≤(periods (s-1)).card := by
  have h49 := seven_once hs h h7
  obtain ⟨B,he⟩ := h7
  have hp : Nat.Prime 7 := by decide
  have hnpos := Nat.sub_pos_of_lt hs
  have hBn : B∣s-1 := he ▸ dvd_mul_left B 7
  have hnot : ¬7∣B := by
    rintro ⟨c,hc⟩
    exact h49 ⟨c,by rw [he,hc];ring⟩
  have hper : orderOf (2:ZMod 7)∣3 := (order_test 7 3).mpr (by decide)
  have hdiff (u : ℕ) (hu : u.Prime) (huB : u∣B) : orderOf (2:ZMod u)≠orderOf (2:ZMod 7) := by
    intro hh
    have hud : u∣7 := (order_test u 3).mp (by rwa [hh])
    exact hnot (((Nat.prime_dvd_prime_iff_eq hu hp).mp hud) ▸ huB)
  obtain ⟨q,r,hq,hqB,hr,hrB,hqr⟩ := different_orders_in_cofactor hs he h
  by_contra hsmall
  obtain ⟨d,_,htwo⟩ := second (mem_periods hnpos hp (show 7∣s-1 from ⟨B,he⟩)) (by omega)
  have hqd := (htwo _ (mem_periods hnpos hq (hqB.trans hBn))).resolve_left (hdiff q hq hqB)
  have hrd := (htwo _ (mem_periods hnpos hr (hrB.trans hBn))).resolve_left (hdiff r hr hrB)
  exact hqr (hqd.trans hrd.symm)

#print axioms seven_once
#print axioms different_orders_in_cofactor
#print axioms three_orders

end HaslerH1SevenOrders
