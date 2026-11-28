import HaslerSquarePrimeSeparation

namespace HaslerSquareReciprocity
open private order_test from HaslerOrderInterface

/-- All dyadic valuations of a two-prime base are allowed. A quartic
factor of class nine modulo sixteen cannot satisfy any power of its base
as a base-two period. -/
theorem no_local_power {p q a e j : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : 0<a)
    (hq : q.Prime) (h9 : q%16=9) (hqs : q ∣ ((2^a*p^e)^2)^2+1) :
    ¬orderOf (2:ZMod q) ∣ (2^a*p^e)^j := by
  intro hd
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  let d := orderOf (2:ZMod q)
  have hq2 : q≠2 := by omega
  have htwo : (2:ZMod q) ≠ 0 := by
    intro hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hs2 : 2∣2^a*p^e := (dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _)
  have hchi : jacobiSym ((2^a*p^e:ℕ):ℤ) q = -1 := by
    rcases HaslerSquareHalfGCD.divisor_character hs2 q hqs with he|he
    · omega
    · exact he.2
  have hns : ¬IsSquare ((2^a*p^e:ℕ):ZMod q) := by
    simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hchi
  have hsquare := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl (by omega : q%8=1))
  have hnod : ¬p∣d := by
    intro hpd
    have hcon := hpd.trans (ZMod.orderOf_dvd_card_sub_one htwo)
    have he : (q:ZMod p)=1 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff q 1 p).mpr (Nat.modEq_of_dvd' hq.pos hcon).symm
    have hps : IsSquare (p:ZMod q) := by
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=q) (q:=p) (by omega) hp2).mpr
      rw [he]; exact IsSquare.one
    apply hns
    push_cast
    exact (hsquare.pow a).mul (hps.pow e)
  have hdcop := (hp.coprime_iff_not_dvd.mpr hnod).symm.pow_right (e*j)
  have hdiv : d ∣ 2^(a*j) := by
    apply hdcop.dvd_of_dvd_mul_right
    simpa only [mul_pow,←pow_mul] using hd
  obtain ⟨z,_,hz⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hhalf := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion q htwo).mp hsquare)
  change d ∣ q/2 at hhalf
  have hlow : z≤2 := by
    by_contra! hh
    have h8 : 8∣q/2 := (show 8∣2^z from pow_dvd_pow 2 (by omega : 3≤z)).trans (hz ▸ hhalf)
    omega
  have hd4 : d∣4 := by rw [hz]; exact pow_dvd_pow 2 hlow
  have h15 : q∣15 := (order_test q 4).mp hd4
  have hl := Nat.le_of_dvd (by decide : 0<15) h15
  exact (by decide : ¬9∣15) ((show q=9 by omega) ▸ h15)

/-- An admissible square with at most one odd prime factor in its root
has only prime factors congruent to one modulo sixteen in k^2+1. -/
theorem quartic_primes {p q a e : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : 0<a)
    (hq : q.Prime) (hqs : q ∣ ((2^a*p^e)^2)^2+1)
    (h : ((2^a*p^e)^2)^4-1 ∣ 2^((2^a*p^e)^2)-1) : q%16=1 := by
  have hs2 : 2∣2^a*p^e := (dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _)
  rcases HaslerSquareHalfGCD.divisor_character hs2 q hqs with he|he
  · exact he.1
  · exact (no_local_power hp hp2 ha hq he.1 hqs
      ((order_test q _).mpr (hqs.trans (HaslerPartial.square_add_one_dvd_of_divisibility h)))).elim

/-- The odd fourth-power class is impossible, even with unrestricted prime support. -/
theorem exclude_odd_fourth {t : ℕ} (ht : Odd t) :
    ¬(4*t^4)^4-1 ∣ 2^(4*t^4)-1 := by
  intro hh
  let s := 2*t^2
  have he : s^2=4*t^4 := by dsimp [s]; ring
  rw [←he] at hh
  have hs : s%4=2 := by obtain ⟨z,hz⟩ := ht.pow (n:=2); dsimp [s]; omega
  obtain ⟨q,_,hq,_,_,hq9,_,hqd,_,_,_⟩ := HaslerSquareContinuation.split_quadratic_successor hs hh
  let : Fact q.Prime := ⟨hq⟩
  have hchi : jacobiSym (s:ℤ) q = -1 := by
    rcases HaslerSquareHalfGCD.divisor_character (by omega : 2∣s) q hqd with he|he
    · omega
    · exact he.2
  have hns : ¬IsSquare (s:ZMod q) := by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hchi
  apply hns
  have hsquare := (ZMod.exists_sq_eq_two_iff (by omega : q≠2)).mpr (Or.inl (by omega : q%8=1))
  dsimp [s]
  push_cast
  exact hsquare.mul ((show Even 2 by decide).isSquare_pow _)

#print axioms no_local_power
#print axioms quartic_primes
#print axioms exclude_odd_fourth
end HaslerSquareReciprocity