import HaslerOrderInterface
import HaslerPredecessorSquare
import Batteries.Tactic.OpenPrivate

namespace HaslerSquareStrip

open private order_test from HaslerOrderInterface

/-- Below the cubic threshold a large local prime-power order at the
quartic factors of the root is supported on an entire successor prime. -/
theorem localize {s p e q : ℕ} (hs : 1<s) (hs2 : 2∣s) (hp : p.Prime) (hp2 : p≠2)
    (hps : p^e ∣ s) (hsmall : s^2 < (2*p^e)^3)
    (hq : q.Prime) (hqd : q ∣ s^4-1) (ho : p^e ∣ orderOf (2 : ZMod q)) :
    q=s+1 ∨ q=s^2+1 := by
  let M := 2*p^e
  have hcop := (Nat.coprime_primes Nat.prime_two hp |>.mpr hp2.symm).pow_right e
  have hMs : M ∣ s := hcop.mul_dvd_of_dvd_of_dvd hs2 hps
  have hq2 : q ≠ 2 := by
    intro hh; subst q
    have hd := hs2.trans (dvd_pow_self s (by decide : 4 ≠ 0))
    have hh0 : s^4-1+1=s^4 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hs.le)
    omega
  have hqn : (2:ZMod q) ≠ 0 := by
    intro hz; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  let : Fact q.Prime := ⟨hq⟩
  have h2q : 2∣q-1 := by obtain ⟨j,hj⟩ := hq.odd_of_ne_two hq2; omega
  have hMq : M ∣ q-1 := hcop.mul_dvd_of_dvd_of_dvd h2q (ho.trans (ZMod.orderOf_dvd_card_sub_one hqn))
  have hM : 1 ≤ M := by dsimp [M]; have := Nat.one_le_pow e p hp.pos; omega
  change s^2 < M^3 at hsmall
  have hsq : s < M^2 := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_left hh 2
    have hpow : M^3 ≤ M^(2*2) := Nat.pow_le_pow_right hM (by decide)
    rw [pow_mul] at hpow
    omega
  have hprod : s^4-1 = (s-1)*(s+1)*(s^2+1) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
    rw [hj,Nat.succ_eq_add_one,Nat.add_sub_cancel]; apply Nat.sub_eq_of_eq_add; ring
  rw [hprod] at hqd
  rcases hq.dvd_mul.mp hqd with hd|hd
  · rcases hq.dvd_mul.mp hd with hd|hd
    · exact (hsq.not_ge (HaslerPartial.square_le_of_dvd_sub_one hs hq.one_lt hd hMs hMq)).elim
    · left; by_contra hh
      have hlt := Nat.le_of_dvd (Nat.succ_pos _) hd
      have hl := HaslerPartial.square_bound_of_proper_plus_factor hq.one_lt (by omega : q < s+1) hd hMs hMq
      nlinarith only [hsq,hl,hM]
  · right; by_contra hh
    have hlt := Nat.le_of_dvd (Nat.succ_pos _) hd
    exact hsmall.not_ge (HaslerPartial.cube_bound_of_proper_square_plus_factor hq.one_lt
      (by omega : q < s^2+1) hd hMs hMq)

/-- Write s=c*p^e. In the cubic exceptional range a whole factor p^e
can be removed from the exponent s² at s⁴−1 unless the entire modulus
s²+1 is prime and fails the shortened period. No maximality of e or
primality of s+1 is required. -/
theorem strip_iff {s c p e : ℕ} (hs : 1<s) (hs2 : 2∣s) (hp : p.Prime) (hp2 : p≠2)
    (hsc : s=c*p^e) (hsmall : s^2 < (2*p^e)^3) (h : (s^2)^4-1 ∣ 2^(s^2)-1) :
    s^4-1 ∣ 2^(s*c)-1 ↔ ((s^2+1).Prime → orderOf (2 : ZMod (s^2+1)) ∣ s*c) := by
  have hsub : s^4-1 ∣ (s^2)^4-1 := by
    rw [show (s^2)^4 = (s^4)^2 by ring]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have hfac : s^2+1 ∣ s^4-1 := by
    refine ⟨s^2-1,Nat.sub_eq_of_eq_add ?_⟩
    have hx : s^2-1+1=s^2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hs.le)
    rw [show s^4=(s^2)^2 by ring]
    generalize s^2-1=z at hx ⊢
    rw [← hx]; ring
  constructor
  · intro hshort _
    exact (order_test _ _).mpr (hfac.trans hshort)
  intro hone
  by_contra hshort
  have hfull := hsub.trans h
  let T := ∑ i ∈ Finset.range (p^e), ((2:ℕ)^(s*c))^i
  have hprod : s^4-1 ∣ T*(2^(s*c)-1) := by
    dsimp [T]; rw [geom_sum_mul_of_one_le (Nat.one_le_pow _ _ (by decide)),← pow_mul]
    rwa [show s*c*p^e = s^2 by rw [mul_assoc,←hsc]; ring]
  have hnc : ¬ (s^4-1).Coprime T := fun hc => hshort (hc.dvd_mul_left.mp hprod)
  obtain ⟨q,hq,hqd,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hper := (order_test _ _).mpr (hqd.trans hfull)
  let d := orderOf (2 : ZMod q)
  have hn : ¬d ∣ s*c := by
    intro hds
    have hh := orderOf_dvd_iff_pow_eq_one.mp hds
    have hpq : q ∣ p^e := (ZMod.natCast_eq_zero_iff _ _).mp
      (by simpa [T,hh] using (ZMod.natCast_eq_zero_iff T q).mpr hqt)
    have hqs : q ∣ s := hsc ▸ hpq.trans (dvd_mul_left _ _)
    have hq4 := hqs.trans (dvd_pow_self s (by decide : 4 ≠ 0))
    have hall : q∣(s^4-1)+1 := by rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ hs.le)]
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqd).mpr hall)
  have hpe : p^e ∣ d := by
    have hd : d ∣ c^2*p^(e+e) := by
      rw [pow_add,← pow_two, ← mul_pow, ← hsc]; exact hper
    obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp hd
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hy
    by_cases hh : e ≤ i
    · rw [hxy,hi]; exact (pow_dvd_pow p hh).trans (dvd_mul_left _ _)
    · exfalso; apply hn
      rw [hxy,hi, hsc,show c*p^e*c=c^2*p^e by ring]
      exact Nat.mul_dvd_mul hx (pow_dvd_pow p (by omega))
  rcases localize hs hs2 hp hp2 (hsc ▸ dvd_mul_left _ _) hsmall hq hqd hpe with hq1|hq2
  · have hq0 : (2:ZMod q) ≠ 0 := by
      intro hh
      have hd := orderOf_dvd_iff_pow_eq_one.mp hper
      rw [hh,zero_pow (by positivity : s^2 ≠ 0)] at hd
      let : Fact q.Prime := ⟨hq⟩
      exact zero_ne_one hd
    let : Fact q.Prime := ⟨hq⟩
    have hdq := ZMod.orderOf_dvd_card_sub_one hq0
    have hpred : q-1 = s := by omega
    rw [hpred] at hdq
    exact hn (hdq.trans (dvd_mul_right _ _))
  · subst q
    exact hn (hone hq)

/-- Application to the actual cubic H1 exception, retaining the prime
witness at the root successor and the shortened full-root period. -/
theorem cubic_exception_strip {k p e : ℕ} (hk : 1 < k) (h : k^4-1 ∣ 2^k-1)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) (hpe : p^e ∣ orderOf (2 : ZMod (k-1)))
    (hpk : (p^e)^2 ∣ k) (hsmall : k < (2*p^e)^3) :
    ∃ s c : ℕ, k=s^2 ∧ (s+1).Prime ∧ s=c*p^e ∧
      (s^4-1 ∣ 2^(s*c)-1 ↔ ((s^2+1).Prime → orderOf (2 : ZMod (s^2+1)) ∣ s*c)) := by
  obtain ⟨q,hq,hqo,hks⟩ := HaslerPartial.predecessor_square_prime_witness hk h hp hp2 he hpe hpk hsmall
  let s := q-1
  change k=s^2 at hks
  have hs : 1<s := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_left hh 2
    omega
  have hq2 : q ≠ 2 := by intro hh; change 1 < q-1 at hs; omega
  have hs2 : 2 ∣ s := by obtain ⟨u,hu⟩ := hq.odd_of_ne_two hq2; dsimp [s]; omega
  have h2q : (2:ZMod q) ≠ 0 := by
    intro hz; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  let : Fact q.Prime := ⟨hq⟩
  have hps : p^e ∣ s := hqo.trans (ZMod.orderOf_dvd_card_sub_one h2q)
  obtain ⟨c,hc⟩ := hps
  rw [mul_comm] at hc
  have hsucc : s+1=q := Nat.sub_add_cancel hq.pos
  exact ⟨s,c,hks,hsucc ▸ hq,hc,strip_iff hs hs2 hp hp2 hc (hks ▸ hsmall) (hks ▸ h)⟩

end HaslerSquareStrip
#print axioms HaslerSquareStrip.localize
#print axioms HaslerSquareStrip.strip_iff

#print axioms HaslerSquareStrip.cubic_exception_strip
