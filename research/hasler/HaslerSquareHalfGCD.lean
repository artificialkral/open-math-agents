import HaslerSquareContinuation
import Batteries.Tactic.OpenPrivate

namespace HaslerSquareHalfGCD

open private local_signs from HaslerSquareContinuation

private theorem quartic_prime {s q : ℕ} (hs : 2∣s) (hq : q.Prime) (hd : q ∣ (s^2)^2+1) :
    (q%16 = 1 ∧ jacobiSym (s:ℤ) q = 1) ∨ (q%16 = 9 ∧ jacobiSym (s:ℤ) q = -1) := by
  let : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    intro hh; subst q
    have hs2 := hs.trans (dvd_pow_self s (by decide : 2 ≠ 0))
    have hs4 := hs2.trans (dvd_pow_self (s^2) (by decide : 2 ≠ 0))
    omega
  have hne : (-1:ZMod q) ≠ 1 := by
    intro heq
    have hz : (2:ZMod q)=0 := by linear_combination -heq
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hx := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at hx
  have h4 : (s:ZMod q)^4 = -1 := by linear_combination hx
  have h8 : (s:ZMod q)^8 = 1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,h4]; ring
  have hord : orderOf (s:ZMod q) = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by change (s:ZMod q)^4 ≠ 1; rwa [h4]) h8
  have hn : (s:ZMod q) ≠ 0 := by intro hz; rw [hz,zero_pow (by decide : 8 ≠ 0)] at h8; exact zero_ne_one h8
  have hd8 : 8∣q-1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hn
  have hq0 := hq.pos
  by_cases h1 : q%16=1
  · refine Or.inl ⟨h1,?_⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_one_iff' q hn,ZMod.euler_criterion q hn]
    rw [show q/2 = 8*(q/16) by omega,pow_mul,h8,one_pow]
  · have h9 : q%16=9 := by omega
    refine Or.inr ⟨h9,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
    push_cast
    rw [ZMod.euler_criterion q hn,show q/2=8*(q/16)+4 by omega,pow_add,pow_mul,h8,one_pow,one_mul,h4]
    exact hne

/-- For every divisor of s⁴+1 with s even, the Jacobi symbol of s
recovers the divisor's residue modulo 16. Multiplicities are retained. -/
theorem divisor_character {s : ℕ} (hs : 2∣s) (d : ℕ) (hd : d ∣ (s^2)^2+1) :
    (d%16=1 ∧ jacobiSym (s:ℤ) d=1) ∨ (d%16=9 ∧ jacobiSym (s:ℤ) d= -1) := by
  revert hd
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p n hp ih =>
    intro hd
    have hn : n ≠ 0 := by rintro rfl; simp at hd
    have h₁ := quartic_prime hs hp ((dvd_mul_right _ _).trans hd)
    have h₂ := ih ((dvd_mul_left _ _).trans hd)
    rw [jacobiSym.mul_right' _ hp.ne_zero hn,Nat.mul_mod]
    rcases h₁ with ⟨ha,ja⟩|⟨ha,ja⟩ <;> rcases h₂ with ⟨hb,jb⟩|⟨hb,jb⟩ <;>
      rw [ha,hb,ja,jb] <;> decide

/-- The exact part of s⁴+1 supported on each half-exponent is 9 modulo
16, even when the parts have many or repeated prime divisors. -/
theorem half_gcd {s : ℕ} (hs : s%4=2) (h : (s^2)^4-1 ∣ 2^(s^2)-1) :
    ((s^2)^2+1).gcd (2^(s^2/2)-1) % 16 = 9 ∧
    ((s^2)^2+1).gcd (2^(s^2/2)+1) % 16 = 9 := by
  let N := (s^2)^2+1
  let M := (2:ℕ)^(s^2/2)
  let A := N.gcd (M-1)
  let B := N.gcd (M+1)
  let y : ℤ := (s^2+1 : ℕ)
  change A%16=9 ∧ B%16=9
  have hk8 : s^2%8=4 := by
    rw [show s=4*(s/4)+2 by omega,show (4*(s/4)+2)^2=8*(2*(s/4)^2+2*(s/4))+4 by ring]; omega
  have hM : 2 ∣ M := dvd_pow_self 2 (by omega : s^2/2 ≠ 0)
  have hN16 : N%16=1 := by
    dsimp [N]; rw [show s^2=4*(s^2/4) by omega,show (4*(s^2/4))^2=16*(s^2/4)^2 by ring]; omega
  have hMp : 0 < M := by dsimp [M]; positivity
  have hcop : (M-1).Coprime (M+1) := by
    by_contra hh
    obtain ⟨q,hq,hm,hp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    rw [show M+1=(M-1)+2 by omega] at hp
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((Nat.dvd_add_iff_right hm).mpr hp)
    subst q; omega
  have hAB : A*B=N := by
    apply (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr
    have hf : (M-1)*(M+1)=2^(s^2)-1 := by
      have hM2 : M*M=2^(s^2) := by dsimp [M]; rw [← pow_add,show s^2/2+s^2/2=s^2 by omega]
      have hx : M-1+1=M := by omega
      have hh : (M-1)*(M+1)+1=M*M := by generalize M-1=j at *; rw [← hx]; ring
      omega
    rw [hf]; exact HaslerPartial.square_add_one_dvd_of_divisibility h
  have hA : A ∣ N := Nat.gcd_dvd_left _ _
  have hB : B ∣ N := Nat.gcd_dvd_left _ _
  have hA0 : A ≠ 0 := by rintro hh; rw [hh,zero_mul] at hAB; dsimp [N] at hAB; omega
  have hB0 : B ≠ 0 := by rintro hh; rw [hh,mul_zero] at hAB; dsimp [N] at hAB; omega
  have hya : jacobiSym y A = -1 := by
    have hj : jacobiSym y (A*B) = -1 := hAB ▸ HaslerPartial.jacobi_quadratic_successor_neg hk8
    rw [jacobiSym.mul_right' _ hA0 hB0] at hj
    have hnb : jacobiSym y B ≠ -1 := by
      intro hneg
      obtain ⟨q,hq,hqd,hjq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hneg
      have ⟨h9,h1⟩ := (local_signs hs hq (hqd.trans hB) h).1
        (by simpa [y] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hjq)
      have hqplus : q ∣ M+1 := hqd.trans (Nat.gcd_dvd_right _ _)
      have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqplus
      have hM1 : (M:ZMod q) = 1 := by push_cast [M]; exact h1
      push_cast at hz
      rw [hM1] at hz
      have hd2 : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by norm_num at hz ⊢; assumption)
      have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2
      omega
    rcases jacobiSym.trichotomy y B with hb|hb|hb <;> simp_all
  have hs2 : 2 ∣ s := by omega
  have h9 : A%16=9 := by
    rcases divisor_character hs2 A hA with ⟨_,ja⟩|⟨ha,_⟩
    · have hneg : jacobiSym ((s:ℤ)*y) A= -1 := by rw [jacobiSym.mul_left,ja,hya,one_mul]
      obtain ⟨q,hq,hqd,hjq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hneg
      have ⟨hq9,hm⟩ := (local_signs hs hq (hqd.trans hA) h).2
        (by simpa [y] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hjq)
      have hqd' : q ∣ M-1 := hqd.trans (Nat.gcd_dvd_right _ _)
      have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.modEq_of_dvd' hMp hqd')
      have hMm : (M:ZMod q) = -1 := by push_cast [M]; exact hm
      rw [Nat.cast_one,hMm] at hz
      have hzero : (2:ZMod q)=0 := by linear_combination hz
      have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hzero)
      omega
    · exact ha
  refine ⟨h9,?_⟩
  rcases divisor_character hs2 B hB with ⟨hb,_⟩|⟨hb,_⟩
  · rw [← hAB,Nat.mul_mod,h9,hb] at hN16; contradiction
  · exact hb

end HaslerSquareHalfGCD
#print axioms HaslerSquareHalfGCD.divisor_character
#print axioms HaslerSquareHalfGCD.half_gcd
