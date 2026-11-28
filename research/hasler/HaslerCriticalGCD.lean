import HaslerCriticalDyadicPrime

namespace HaslerCriticalGCD
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- A necessary condition for a whole dyadic layer to pass any power
period. The test involves only s modulo 2^H-1, including multiplicities. -/
theorem residue {s p a e f j : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : 0<a)
    (hs : s=2^a*p^e) (hf : 2≤f)
    (hper : s^(2^f)+1 ∣ 2^(s^j)-1) :
    (s^(2^f)+1).gcd (2^(2^f)-1) ≡ 1 [MOD 4*2^f] := by
  let H := (2:ℕ)^f
  let N := s^H+1
  let M := (2:ℕ)^H-1
  let G := N.gcd M
  have hN : N≠0 := by dsimp [N]; omega
  have hs2 : 2∣s := hs ▸ (dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _)
  have hff (t:ℕ) (ht:2≤t) : t+2 ≤ (2:ℕ)^t := by
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ]; omega
  have hNpow : 4*H ∣ s^H := by
    have h4 : 4*H=2^(f+2) := by dsimp [H]; rw [pow_add]; ring
    rw [h4]
    exact (pow_dvd_pow 2 (hff f hf)).trans (pow_dvd_pow_of_dvd hs2 H)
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
    have hM := HaslerCriticalDyadicPrime.critical_power hp hp2 hs hf hq hi hqform hqpow hper
    have hG : q^i∣G := Nat.dvd_gcd hqpow hM
    have hbad := Nat.mul_dvd_mul hG hqc
    rw [←pow_succ,←hc] at hbad
    exact (Nat.pow_succ_factorization_not_dvd hN hq hbad).elim
  have hcres := modEq_one_of_prime_divisors hc0 hcert
  have he := hNres
  rw [hc] at he
  exact (by simpa using (hcres.mul_left G).symm : G ≡ G*c [MOD 4*H]).trans he

#print axioms residue
end HaslerCriticalGCD