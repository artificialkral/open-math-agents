import HaslerSquareReciprocity

namespace HaslerEvenValuationFive
open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- For a root having square dyadic part and a single odd prime, every
prime of class 5 mod 8 in the quadratic successor fails every power
period, with the sole possible exception of 5 itself. -/
theorem local_obstruction {s p q a e j : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hs : s=4^a*p^e) (hq : q.Prime) (hq5 : q%8=5) (hne : q≠5)
    (hqs : q∣s^2+1) : ¬orderOf (2:ZMod q)∣s^j := by
  intro hd
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let d := orderOf (2:ZMod q)
  have hq2 : q≠2 := by omega
  have htwo : (2:ZMod q) ≠ 0 := by
    intro hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hneg : (-1:ZMod q)≠1 := fun hh => htwo (by linear_combination -hh)
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqs
  push_cast at hz
  have hs2 : (s:ZMod q)^2=-1 := eq_neg_of_add_eq_zero_left hz
  have hs4 : (s:ZMod q)^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs2]; norm_num
  have hsn : (s:ZMod q)≠0 := by intro h0; rw [h0,zero_pow (by decide : 4≠0)] at hs4; exact zero_ne_one hs4
  have hns : ¬IsSquare (s:ZMod q) := by
    intro hsq
    have he := (ZMod.euler_criterion q hsn).mp hsq
    rw [show q/2=4*(q/8)+2 by omega,pow_add,pow_mul,hs4,one_pow,one_mul,hs2] at he
    exact hneg he
  have hdq : d∣q-1 := ZMod.orderOf_dvd_card_sub_one htwo
  have hnod : ¬p∣d := by
    intro hpd
    have hcon := hpd.trans hdq
    have he : (q:ZMod p)=1 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff q 1 p).mpr (Nat.modEq_of_dvd' hq.pos hcon).symm
    have hps : IsSquare (p:ZMod q) := by
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=q) (q:=p) (by omega) hp2).mpr
      rw [he]; exact IsSquare.one
    apply hns
    rw [hs]; push_cast
    have hfour : IsSquare (4 : ZMod q) := ⟨2,by ring⟩
    exact (hfour.pow a).mul (hps.pow e)
  have hc := (hp.coprime_iff_not_dvd.mpr hnod).symm.pow_right (e*j)
  have hd2 : d∣2^(2*a*j) := by
    apply hc.dvd_of_dvd_mul_right
    simpa only [hs,show (4:ℕ)=2^2 by decide,mul_pow,←pow_mul] using hd
  obtain ⟨z,_,hz⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
  have hlow : z≤2 := by
    by_contra! hh
    have h8 : 8∣q-1 := (show 8∣2^z from pow_dvd_pow 2 (by omega : 3≤z)).trans (hz ▸ hdq)
    omega
  have hd4 : d∣4 := by rw [hz]; exact pow_dvd_pow 2 hlow
  have h15 : q∣3*5 := (order_test q 4).mp hd4
  rcases hq.dvd_mul.mp h15 with h|h
  · have h3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h; omega
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h)

/-- The presence of 5 in s²+1 forces an inadmissible prime in the same
factor. No exponent j (nor any power of two valuation a>0) is bounded. -/
theorem exclude_base {s p a e : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : 0<a)
    (hs : s=4^a*p^e) (h5 : 5∣s^2+1) (j : ℕ) :
    ¬s^2+1 ∣ 2^(s^j)-1 := by
  intro hper
  have hs4 : 4∣s := hs ▸ (dvd_pow_self 4 ha.ne').trans (dvd_mul_right _ _)
  have hs8 : 8∣s^2 := (by decide : 8∣4^2).trans (pow_dvd_pow_of_dvd hs4 2)
  have hsnot : ¬5∣s := by
    intro hds
    have hs25 := hds.trans (dvd_pow_self s (by decide : 2≠0))
    omega
  have h25 : ¬25∣s^2+1 := by
    intro h
    have ht := (order_test 25 _).mpr (h.trans hper)
    have hord : orderOf (2:ZMod 25)=20 := by
      exact (orderOf_eq_iff (by decide : 0<20)).mpr ⟨by decide,by decide⟩
    rw [hord] at ht
    exact hsnot ((by decide : Nat.Prime 5).dvd_of_dvd_pow ((by decide : 5∣20).trans ht))
  obtain ⟨t,ht⟩ := h5
  have ht0 : t≠0 := by intro he; rw [he] at ht; omega
  have ht5 : ¬5∣t := by
    intro hh
    exact h25 (ht ▸ Nat.mul_dvd_mul_left 5 hh)
  have hpr (q:ℕ) (hq:q.Prime) (hqt:q∣t) : q ≡ 1 [MOD 8] := by
    have hqs := hqt.trans (ht ▸ dvd_mul_left t 5)
    have hq2 : q≠2 := by
      rintro rfl
      have hz := (by decide : 2∣8).trans hs8
      omega
    have h4 : 4∣q-1 := by
      let : Fact q.Prime := ⟨hq⟩
      have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqs
      push_cast at hz
      have h4ne := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz)
      have hodd := hq.odd_of_ne_two hq2
      obtain ⟨z,hz⟩ := hodd
      omega
    change q%8=1%8
    by_contra hn
    have hq5 : q%8=5 := by have := hq.pos; omega
    exact local_obstruction hp hp2 hs hq hq5 (fun he => ht5 (he ▸ hqt)) hqs ((order_test q _).mpr (hqs.trans hper))
  have ht8 := modEq_one_of_prime_divisors ht0 hpr
  change t%8=1%8 at ht8
  omega

/-- The congruence condition p=±2 mod 5 excludes every positive power
of every base 4^a*p^(2b+1), with a positive. -/
theorem exclude {p a b j : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : 0<a)
    (hp5 : p%5=2 ∨ p%5=3) :
    ¬((4^a*p^(2*b+1))^j)^4-1 ∣ 2^((4^a*p^(2*b+1))^j)-1 := by
  let s := 4^a*p^(2*b+1)
  have hpos : 1≤s := Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _)
  have hpmod : (p:ZMod 5)^2 = -1 := by
    rw [← ZMod.natCast_mod p 5]
    rcases hp5 with hh|hh <;> rw [hh] <;> decide
  have h5 : 5∣s^2+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [s]; push_cast
    have hf : ((4:ZMod 5)^a)^2=1 := by
      rw [←pow_mul,Nat.mul_comm a 2,pow_mul,show (4:ZMod 5)^2=1 by decide,one_pow]
    rw [mul_pow,hf,one_mul,←pow_mul,Nat.mul_comm (2*b+1) 2,pow_mul,hpmod]
    rw [pow_succ,pow_mul,show (-1:ZMod 5)^2=1 by decide,one_pow,one_mul,neg_add_cancel]
  intro full
  apply exclude_base hp hp2 ha (s:=s) rfl h5 j
  apply dvd_trans _ full
  have hfac : s^2+1 ∣ s^4-1 := by
    refine ⟨s^2-1,Nat.sub_eq_of_eq_add ?_⟩
    have hz := Nat.sub_add_cancel (Nat.one_le_pow 2 s hpos)
    rw [show s^4=(s^2)^2 by ring]
    generalize s^2-1=y at hz ⊢
    rw [←hz]; ring
  apply hfac.trans
  rw [show (s^j)^4=(s^4)^j by ring]
  exact Nat.sub_one_dvd_pow_sub_one _ _

#print axioms local_obstruction
#print axioms exclude_base
#print axioms exclude
end HaslerEvenValuationFive