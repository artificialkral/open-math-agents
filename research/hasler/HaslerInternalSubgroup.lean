import HaslerMergedLadder
import HaslerOrderInterface

namespace HaslerInternalSubgroup

open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- If the predecessor order is dyadic and 4 divides k, the predecessor
itself detects exponents of odd sign through a factor of three. -/
theorem predecessor_three {k t : ℕ} (hk : 1<k) (h4 : 4∣k)
    (hd : orderOf (2 : ZMod (k-1))=2^t) : 3∣k-1 := by
  by_contra h3
  have hM := (order_test _ _).mp (hd ▸ dvd_refl _ : orderOf (2 : ZMod (k-1))∣2^t)
  have hres : k-1 ≡ 1 [MOD 4] := by
    apply modEq_one_of_prime_divisors (by omega)
    intro q hq hqk
    let : Fact q.Prime := ⟨hq⟩
    have ho := (order_test q _).mpr (hqk.trans hM)
    obtain ⟨s,hs,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ho
    have h2 : 2≤s := by
      by_contra! hsmall
      have hq3 := (order_test q 2).mp (he ▸ (pow_dvd_pow 2 (by omega : s≤1)) : orderOf (2 : ZMod q)∣2)
      exact h3 (((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3) ▸ hqk)
    have hpos : (2 : ZMod q)≠0 := by
      intro hz
      have hp := orderOf_dvd_iff_pow_eq_one.mp ho
      rw [hz,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at hp
      exact zero_ne_one hp
    have hq4 := (pow_dvd_pow 2 h2).trans (he ▸ ZMod.orderOf_dvd_card_sub_one hpos : 2^s∣q-1)
    exact (Nat.modEq_of_dvd' hq.one_le hq4).symm
  change (k-1)%4=1%4 at hres
  omega

private theorem order_k {k : ℕ} (hk : 1<k) : orderOf (k : ZMod (k^4-1))=4 := by
  let N := k^4-1
  have hM : (k:ZMod N)^4=1 := by
    have h := (ZMod.natCast_eq_natCast_iff 1 (k^4) N).mpr
      (Nat.modEq_of_dvd' (Nat.one_le_pow 4 k hk.le) (dvd_refl N))
    simpa using h.symm
  have hmin : (k:ZMod N)^2≠1 := by
    intro h
    have hh := (ZMod.natCast_eq_natCast_iff 1 (k^2) N).mp (by push_cast; exact h.symm)
    have hz := (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 k hk.le)).mp hh
    have hp := one_lt_pow₀ hk (by decide : (2:ℕ)≠0)
    have hle := Nat.le_of_dvd (by omega : 0<k^2-1) hz
    have hlt := Nat.pow_lt_pow_right hk (by decide : 2<4)
    dsimp [N] at hle; omega
  exact orderOf_eq_prime_pow (p:=2) (n:=1) hmin hM

/-- The exact kernel of the exponent map for 2, k and -1 modulo k⁴−1.
Only the even sign is permitted, and no mixed relation is present. -/
theorem relation {k D : ℕ} (hk : 1<k) (h4 : 4∣D) (h3 : 3∣k-1)
    (hd : orderOf (2 : ZMod (k-1))=D) (hM : k^4-1 ∣ 2^D-1) (s r e : ℕ) :
    (2 : ZMod (k^4-1))^s*(k : ZMod (k^4-1))^r*(-1)^e=1 ↔
      D∣s ∧ 4∣r ∧ 2∣e := by
  let N := k^4-1
  let P := k-1
  have hp : P∣N := Nat.sub_one_dvd_pow_sub_one k 4
  have hk1 : (k:ZMod P)=1 := by
    have h := (ZMod.natCast_eq_natCast_iff 1 k P).mpr (Nat.modEq_of_dvd' hk.le (dvd_refl P))
    simpa using h.symm
  have hperiod := (order_test N D).mpr hM
  have hK := order_k hk
  constructor
  · intro hh
    have hz := congrArg (ZMod.castHom hp (ZMod P)) hh
    simp only [map_mul,map_pow,map_ofNat,map_natCast,map_neg,map_one,hk1,one_pow,mul_one] at hz
    have he : Even e := by
      rcases Nat.even_or_odd e with h|h
      · exact h
      · rw [h.neg_one_pow] at hz
        have hneg : (2 : ZMod P)^s = -1 := by linear_combination -hz
        have hs2 : D∣s*2 := by
          rw [←hd]
          apply orderOf_dvd_of_pow_eq_one
          rw [pow_mul,hneg]; ring
        have hevs : Even s := even_iff_two_dvd.mpr (by have := h4.trans hs2; omega)
        have h3z := congrArg (ZMod.castHom h3 (ZMod 3)) hneg
        simp only [map_pow,map_ofNat,map_neg,map_one] at h3z
        have htw : (2 : ZMod 3)=-1 := by decide
        rw [htw,hevs.neg_one_pow] at h3z
        exact (by decide : ¬(1:ZMod 3)=-1) h3z |>.elim
    rw [he.neg_one_pow,mul_one] at hz hh
    have hs : D∣s := hd ▸ orderOf_dvd_of_pow_eq_one hz
    rw [orderOf_dvd_iff_pow_eq_one.mp (hperiod.trans hs),one_mul] at hh
    exact ⟨hs,hK ▸ orderOf_dvd_of_pow_eq_one hh,even_iff_two_dvd.mp he⟩
  · rintro ⟨hs,hr,he⟩
    have hkr : (k:ZMod N)^r=1 := orderOf_dvd_iff_pow_eq_one.mp (hK ▸ hr)
    rw [orderOf_dvd_iff_pow_eq_one.mp (hperiod.trans hs),one_mul,hkr,
      (even_iff_two_dvd.mpr he).neg_one_pow,mul_one]

/-- In the internal H2 branch the predecessor always supplies the factor
of three. Testing a power of any mixed base supplies its full order test. -/
theorem h2 {k t : ℕ} (hk : 1<k) (ht : 2≤t) (hdk : 2^t∣k)
    (hd : orderOf (2 : ZMod (k-1))=2^t) (hM : k^4-1∣2^(2^t)-1) :
    3∣k-1 ∧ ∀ s r e m : ℕ,
      ((2 : ZMod (k^4-1))^s*(k : ZMod (k^4-1))^r*(-1)^e)^m=1 ↔
        2^t∣s*m ∧ 4∣r*m ∧ 2∣e*m := by
  have h4 : 4∣2^t := pow_dvd_pow 2 ht
  have h3 := predecessor_three hk (h4.trans hdk) hd
  refine ⟨h3,fun s r e m => ?_⟩
  simp only [mul_pow,←pow_mul]
  exact relation hk h4 h3 hd hM _ _ _

end HaslerInternalSubgroup
#print axioms HaslerInternalSubgroup.predecessor_three
#print axioms HaslerInternalSubgroup.relation
#print axioms HaslerInternalSubgroup.h2