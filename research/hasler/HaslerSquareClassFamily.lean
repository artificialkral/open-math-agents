import HaslerSquareClassGCD
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace HaslerSquareClassFamily
open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- Each of the other primes in the residual Mersenne number sees
a square class, preventing the parity compensation required by 5. -/
theorem exclude_base {s p m a e j : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : 0<a)
    (hm : 0<m) (hs : s=4^a*p^e*m^2) (h5 : 5∣s^2+1)
    (hpM : p ≡ 1 [MOD ordCompl[5] (2^(4*m^(2*j))-1)]) :
    ¬s^2+1 ∣ 2^(s^j)-1 := by
  intro hper
  let M := (2:ℕ)^(4*m^(2*j))-1
  let T := ordCompl[5] M
  have hs4 : 4∣s := hs ▸ ((dvd_pow_self 4 ha.ne').trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hs8 : 8∣s^2 := (by decide : 8∣4^2).trans (pow_dvd_pow_of_dvd hs4 2)
  have hsnot : ¬5∣s := by
    intro hh; have hs25 := hh.trans (dvd_pow_self s (by decide : 2≠0)); omega
  have h25 : ¬25∣s^2+1 := by
    intro h
    have ht := (order_test 25 _).mpr (h.trans hper)
    have hord : orderOf (2:ZMod 25)=20 := (orderOf_eq_iff (by decide : 0<20)).mpr ⟨by decide,by decide⟩
    rw [hord] at ht
    exact hsnot ((by decide : Nat.Prime 5).dvd_of_dvd_pow ((by decide : 5∣20).trans ht))
  obtain ⟨t,ht⟩ := h5
  have ht0 : t≠0 := by omega
  have ht5 : ¬5∣t := fun hh => h25 (ht ▸ Nat.mul_dvd_mul_left 5 hh)
  have hpr (q:ℕ) (hq:q.Prime) (hqt:q∣t) : q ≡ 1 [MOD 8] := by
    let : Fact q.Prime := ⟨hq⟩
    have hqs := hqt.trans (ht ▸ dvd_mul_left t 5)
    have hq2 : q≠2 := by
      rintro rfl; have hz := (by decide : 2∣8).trans hs8; omega
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqs
    push_cast at hz
    have hS : (s:ZMod q)^2=-1 := eq_neg_of_add_eq_zero_left hz
    have hq4 : q%4=1 := by
      have h4ne := ZMod.mod_four_ne_three_of_sq_eq_neg_one hS
      obtain ⟨z,hz⟩ := hq.odd_of_ne_two hq2
      omega
    change q%8=1%8
    by_contra hn
    have hqform : q-1=2*2^1*(2*(q/8)+1) := by omega
    have hM : q∣M := by
      have hh := HaslerSquareClassGCD.critical (f:=1) (i:=1) hp hp2 hs hm (by decide)
        hq (by decide) hqform (by simpa using hqs) hper
      simpa [M] using hh
    have hT : q∣T := by
      rw [←Nat.ordProj_mul_ordCompl_eq_self M 5] at hM
      rcases hq.dvd_mul.mp hM with hh|hh
      · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hh)
        exact (ht5 (he ▸ hqt)).elim
      · exact hh
    have hp1 : (p:ZMod q)=1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff p 1 q).mpr (hpM.of_dvd hT)
    let z := (2:ZMod q)^a*m
    have hsz : (s:ZMod q) = z^2 := by
      rw [hs]; push_cast; rw [hp1,one_pow,mul_one]; dsimp [z]
      rw [mul_pow,←pow_mul,Nat.mul_comm a 2,pow_mul,show (2:ZMod q)^2=4 by ring]
    have h4 : z^4=-1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,←hsz]; exact hS
    have h8 : z^8=1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,h4]; norm_num
    have htwo : (2:ZMod q)≠0 := by
      intro hzero
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hzero))
    have hd : orderOf z=8 := orderOf_eq_prime_pow (n:=2) (p:=2)
      (by change z^4≠1; rw [h4]; exact fun hh => htwo (by linear_combination -hh)) h8
    have hzn : z≠0 := by intro hh; rw [hh,zero_pow (by decide : 8≠0)] at h8; exact zero_ne_one h8
    have hqd := ZMod.orderOf_dvd_card_sub_one hzn
    rw [hd] at hqd
    omega
  have ht8 := modEq_one_of_prime_divisors ht0 hpr
  change t%8=1%8 at ht8
  omega

/-- For every prescribed square multiplier m coprime to 5 and every
power j, one arithmetic progression of primes is excluded uniformly in
the free dyadic exponent and free odd exponent of the distinguished prime. -/
theorem exclude {p m a b j : ℕ} (hp : p.Prime) (hp2 : p≠2) (hm : ¬5∣m)
    (ha : 0<a) (hp5 : p ≡ 2 [MOD 5])
    (hpM : p ≡ 1 [MOD ordCompl[5] (2^(4*m^(2*j))-1)]) :
    ¬((4^a*p^(2*b+1)*m^2)^j)^4-1 ∣ 2^((4^a*p^(2*b+1)*m^2)^j)-1 := by
  let s := 4^a*p^(2*b+1)*m^2
  have hmpos : 0<m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero _))
  have hpos : 1≤s := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _)) (pow_pos hmpos _)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf : ((4:ZMod 5)^a)^2=1 := by rw [←pow_mul,Nat.mul_comm a 2,pow_mul,show (4:ZMod 5)^2=1 by decide,one_pow]
  have hpmod : (p:ZMod 5)=2 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff p 2 5).mpr hp5
  have hm4 : (m:ZMod 5)^4=1 := by
    have hinj : (m:ZMod 5) ≠ 0 := fun hh => hm ((ZMod.natCast_eq_zero_iff m 5).mp hh)
    exact orderOf_dvd_iff_pow_eq_one.mp (ZMod.orderOf_dvd_card_sub_one hinj)
  have h5 : 5∣s^2+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [s]; push_cast
    rw [mul_pow,mul_pow,hf,one_mul,←pow_mul (m:ZMod 5),show (2:ℕ)*2=4 by decide,hm4,mul_one,
      hpmod,←pow_mul,Nat.mul_comm (2*b+1) 2,pow_mul,show (2:ZMod 5)^2=-1 by decide,
      (show Odd (2*b+1) from ⟨b,rfl⟩).neg_one_pow,neg_add_cancel]
  intro full
  apply exclude_base hp hp2 ha hmpos (s:=s) rfl h5 hpM
  apply dvd_trans _ full
  have hfac : s^2+1 ∣ s^4-1 := by
    refine ⟨s^2-1,Nat.sub_eq_of_eq_add ?_⟩
    have hz := Nat.sub_add_cancel (Nat.one_le_pow 2 s hpos)
    rw [show s^4=(s^2)^2 by ring]; generalize s^2-1=y at hz ⊢; rw [←hz]; ring
  apply hfac.trans; rw [show (s^j)^4=(s^4)^j by ring]
  exact Nat.sub_one_dvd_pow_sub_one _ _

/-- The prime progression is inhabited above every bound, without
factoring a Mersenne number or imposing a bound on the support of m. -/
theorem arbitrarily_large (m j L : ℕ) (hm : ¬5∣m) :
    ∃ p > max L (max m 2), p.Prime ∧ ∀ a b : ℕ, 0<a →
       ¬((4^a*p^(2*b+1)*m^2)^j)^4-1 ∣ 2^((4^a*p^(2*b+1)*m^2)^j)-1 := by
  let M := (2:ℕ)^(4*m^(2*j))-1
  let T := ordCompl[5] M
  have hmpos : 0<m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero _))
  have hpM : 1 < (2:ℕ)^(4*m^(2*j)) := one_lt_pow₀ (by decide) (by positivity)
  have hM : M ≠ 0 := by dsimp [M]; omega
  have hT := Nat.ordCompl_pos 5 hM
  obtain ⟨R,hR5,hRT⟩ := Nat.chineseRemainder (Nat.coprime_ordCompl (by decide : Nat.Prime 5) hM) 2 1
  have h5cop : R.Coprime 5 := by change R.gcd 5=1; rw [hR5.gcd_eq]; decide
  have hTcop : R.Coprime T := by change R.gcd T=1; rw [hRT.gcd_eq]; simp
  obtain ⟨p,hlarge,hp,hR⟩ := Nat.forall_exists_prime_gt_and_modEq (max L (max m 2))
    (q:=5*T) (by exact Nat.mul_ne_zero (by decide) hT.ne') (h5cop.mul_right hTcop)
  have hpf := (hR.of_dvd (dvd_mul_right 5 T)).trans hR5
  have hpt := (hR.of_dvd (dvd_mul_left T 5)).trans hRT
  refine ⟨p,hlarge,hp,?_⟩
  intro a b ha
  exact exclude hp (by omega) hm ha hpf hpt

#print axioms exclude_base
#print axioms exclude
#print axioms arbitrarily_large
end HaslerSquareClassFamily