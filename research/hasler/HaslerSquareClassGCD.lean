import HaslerCriticalGCD

namespace HaslerSquareClassGCD
open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- At a critical prime, the distinguished odd prime p is absent from
the order even if the square multiplier m has arbitrarily many prime factors. -/
private theorem reduced {s p q a e m j D w : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hq : q.Prime) (hq4 : q%4=1) (hqshape : q-1=D*(2*w+1))
    (hs : s=4^a*p^e*m^2) (hns : ¬ IsSquare (s:ZMod q))
    (hper : orderOf (2:ZMod q)∣s^j) : orderOf (2:ZMod q)∣D*m^(2*j) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let d := orderOf (2:ZMod q)
  have htwo : (2:ZMod q) ≠ 0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz)
    omega
  have hdq : d∣q-1 := ZMod.orderOf_dvd_card_sub_one htwo
  have hn : ¬p∣d := by
    intro hh
    have he : (q:ZMod p)=1 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff q 1 p).mpr (Nat.modEq_of_dvd' hq.pos (hh.trans hdq)).symm
    have hps : IsSquare (p:ZMod q) := by
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=q) (q:=p) hq4 hp2).mpr
      rw [he]; exact IsSquare.one
    apply hns
    rw [hs]; push_cast
    have h4 : IsSquare (4:ZMod q) := ⟨2,by ring⟩
    exact ((h4.pow a).mul (hps.pow e)).mul ((show Even 2 by decide).isSquare_pow _)
  have hc := (hp.coprime_iff_not_dvd.mpr hn).symm.pow_right (e*j)
  have hdiv : d∣2^(2*a*j)*m^(2*j) := by
    apply hc.dvd_of_dvd_mul_right
    simpa only [hs,show (4:ℕ)=2^2 by decide,mul_pow,←pow_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hper
  obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp hdiv
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  have hxq : x∣D*(2*w+1) := hqshape ▸ (hxy ▸ dvd_mul_right x y).trans hdq
  have hxodd : x.Coprime (2*w+1) := hb ▸ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣2*w+1)).pow_left b
  change d∣D*m^(2*j)
  exact hxy ▸ Nat.mul_dvd_mul (hxodd.dvd_of_dvd_mul_right hxq) hy

/-- Every critical prime power of the entire successor survives in an
explicit Mersenne number independent of the distinguished prime p. -/
theorem critical {s p q a e f i j w m : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hs : s=4^a*p^e*m^2) (hm : 0<m) (hf : 0<f) (hq : q.Prime) (hi : 0 < i)
    (hqform : q-1=2*2^f*(2*w+1)) (hqs : q^i ∣ s^(2^f)+1)
    (hper : s^(2^f)+1 ∣ 2^(s^j)-1) : q^i ∣ 2^(2*2^f*m^(2*j))-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let H := (2:ℕ)^f
  have hH : 2∣H := dvd_pow_self 2 hf.ne'
  have hQ : q=2*H*(2*w+1)+1 := by change q-1=2*H*(2*w+1) at hqform; have := hq.pos; omega
  obtain ⟨t,ht⟩ := hH
  have hq4 : q % 4=1 := by rw [hQ,ht,show 2*(2*t)*(2*w+1)=4*(t*(2*w+1)) by ring]; omega
  have htwo : (2:ZMod q) ≠ 0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz)
    omega
  have hqdiv := (dvd_pow_self q hi.ne').trans hqs
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqdiv
  push_cast at hz
  have hsH : (s:ZMod q)^H = -1 := eq_neg_of_add_eq_zero_left hz
  have hsnz : (s:ZMod q)≠0 := by
    intro hh
    rw [hh,zero_pow (by dsimp [H]; positivity : H≠0)] at hsH
    exact one_ne_zero (by linear_combination hsH : (1:ZMod q)=0)
  have hns : ¬IsSquare (s:ZMod q) := by
    intro hh
    have he := (ZMod.euler_criterion q hsnz).mp hh
    have hhalf : q/2=H*(2*w+1) := by rw [hQ,show 2*H*(2*w+1)=2*(H*(2*w+1)) by ring]; omega
    rw [hhalf,pow_mul,hsH,(show Odd (2*w+1) from ⟨w,rfl⟩).neg_one_pow] at he
    exact htwo (by linear_combination -he)
  have hd := reduced hp hp2 hq hq4 hqform hs hns ((order_test q _).mpr (hqdiv.trans hper))
  have hqn : ¬q∣s^j := fun hh => hsnz ((ZMod.natCast_eq_zero_iff _ _).mpr (hq.dvd_of_dvd_pow hh))
  have hpos : 0<s^j := by rw [hs]; exact pow_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _)) (pow_pos hm _)) _
  have hres := HaslerPartial.prime_power_dvd_mersenne_order hpos hq hi hqn (hqs.trans hper)
  obtain ⟨z,hz⟩ := hd
  rw [hz,pow_mul]
  exact hres.trans (Nat.sub_one_dvd_pow_sub_one _ _)

/-- A necessary condition for a whole dyadic layer to pass any power
period. The test involves only s modulo 2^H-1, including multiplicities. -/
theorem residue {s p a e f j m : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : 0<a)
    (hs : s=4^a*p^e*m^2) (hm : 0<m) (hf : 0<f)
    (hper : s^(2^f)+1 ∣ 2^(s^j)-1) :
    (s^(2^f)+1).gcd (2^(2*2^f*m^(2*j))-1) ≡ 1 [MOD 4*2^f] := by
  let H := (2:ℕ)^f
  let N := s^H+1
  let M := (2:ℕ)^(2*H*m^(2*j))-1
  let G := N.gcd M
  have hN : N≠0 := by dsimp [N]; omega
  have hs4 : 4∣s := hs ▸ ((dvd_pow_self 4 ha.ne').trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hs2 : 2∣s := (by decide : 2∣4).trans hs4
  have hNpow : 4*H ∣ s^H := by
    have h4 : 4*H=2^(f+2) := by dsimp [H]; rw [pow_add]; ring
    have hh : f+2 ≤ 2*H := by
      have ht := Nat.lt_two_pow_self (n:=f)
      change f+2 ≤ 2*2^f
      omega
    rw [h4]
    have hnum : (2:ℕ)^(2*H)=4^H := by rw [pow_mul]; rfl
    exact (pow_dvd_pow 2 hh).trans (hnum ▸ pow_dvd_pow_of_dvd hs4 H)
  have hNres : N ≡ 1 [MOD 4*H] :=
    (Nat.modEq_zero_iff_dvd.mpr hNpow).add_right 1
  obtain ⟨c,hc⟩ : G∣N := Nat.gcd_dvd_left _ _
  have hc0 : c≠0 := fun hz => hN (by simp [hc,hz])
  have hcert (q:ℕ) (hq:q.Prime) (hqc:q∣c) : q ≡ 1 [MOD 4*H] := by
    let : Fact q.Prime := ⟨hq⟩
    have hqN : q∣N := hc ▸ hqc.trans (dvd_mul_left _ _)
    have hq2 : q≠2 := by
      rintro rfl
      have h2pow := hs2.trans (dvd_pow_self s (by dsimp [H]; positivity : H≠0))
      change 2∣s^H+1 at hqN
      omega
    have htwo : (2:ZMod q) ≠ 0 := by
      intro hz
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqN
    dsimp [N] at hz; push_cast at hz
    have hSH : (s:ZMod q)^H = -1 := eq_neg_of_add_eq_zero_left hz
    have hS2H : (s:ZMod q)^(2^(f+1))=1 := by rw [pow_succ,pow_mul]; change ((s:ZMod q)^H)^2=1; rw [hSH]; norm_num
    have hn : (s:ZMod q)^H≠1 := by rw [hSH]; exact fun h => htwo (by linear_combination -h)
    have hord : orderOf (s:ZMod q) = 2^(f+1) := orderOf_eq_prime_pow (p:=2) (n:=f) hn hS2H
    have hsnz : (s:ZMod q)≠0 := by intro hh; rw [hh,zero_pow (by positivity : (2:ℕ)^(f+1)≠0)] at hS2H; exact zero_ne_one hS2H
    have ht := ZMod.orderOf_dvd_card_sub_one hsnz
    rw [hord,pow_succ'] at ht
    obtain ⟨z,hz⟩ : (2*H)∣q-1 := ht
    by_cases he : Even z
    · obtain ⟨w,hw⟩ := he
      apply (Nat.modEq_of_dvd' hq.pos _).symm
      exact ⟨w,by rw [hz,hw]; ring⟩
    obtain ⟨w,hw⟩ := Nat.not_even_iff_odd.mp he
    have hqform : q-1=2*2^f*(2*w+1) := by rw [hz,hw]
    let i := N.factorization q
    have hi := hq.factorization_pos_of_dvd hN hqN
    have hqpow : q^i∣N := (hq.pow_dvd_iff_le_factorization hN).mpr le_rfl
    have hM := critical hp hp2 hs hm hf hq hi hqform hqpow hper
    have hG : q^i∣G := Nat.dvd_gcd hqpow hM
    have hbad := Nat.mul_dvd_mul hG hqc
    rw [←pow_succ,←hc] at hbad
    exact (Nat.pow_succ_factorization_not_dvd hN hq hbad).elim
  have hcres := modEq_one_of_prime_divisors hc0 hcert
  have he := hNres
  rw [hc] at he
  exact (by simpa using (hcres.mul_left G).symm : G ≡ G*c [MOD 4*H]).trans he


#print axioms residue
#print axioms critical
end HaslerSquareClassGCD