import HaslerH1MersenneCore

namespace HaslerH1OddExtension

open private root_test from HaslerH1RootDescent
open private order_test from HaslerOrderInterface
open private coprime_sub_one_of_dvd from HaslerQuadraticGap

/-- If an odd prime p divides s and the root-predecessor order divides
b times a power of p, the gcd with the smaller Mersenne number is a
proper nontrivial divisor congruent to minus one modulo p. -/
theorem proper_gcd {s b p a : ℕ} (hs : 1<s)
    (hb : 0<b) (hp : p.Prime) (hp2 : p≠2) (hps : p∣s)
    (hd : orderOf (2:ZMod (s-1))∣b*p^a) :
    let G := (s-1).gcd (2^b-1)
    1<G ∧ G<2^b-1 ∧ p∣G+1 := by
  let G := (s-1).gcd (2^b-1)
  change 1<G ∧ G<2^b-1 ∧ p∣G+1
  have hpow : b*p^a ∣ b*p^(a+1) := Nat.mul_dvd_mul_left b (pow_dvd_pow p (Nat.le_succ a))
  have hpred := (order_test (s-1) _).mp (hd.trans hpow)
  have hg := HaslerPartial.gcd_mersenne_mod_prime_pow (r:=b) (p:=p) (a:=a+1) (b:=0)
    (Nat.sub_pos_of_lt hs).ne' hb.ne' hp (Nat.succ_pos a) (coprime_sub_one_of_dvd hs.le hp hps) hpred
  have hred : G ≡ s-1 [MOD p] := by simpa only [G,pow_zero,mul_one,zero_add,pow_one] using hg
  have hpG : p∣G+1 := Nat.modEq_zero_iff_dvd.mp ((hred.add_right 1).trans
    (by simpa only [Nat.sub_add_cancel hs.le] using (Nat.modEq_zero_iff_dvd.mpr hps)))
  have hGM : G∣2^b-1 := Nat.gcd_dvd_right .. 
  have hGpos : 0<G := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left ..) (Nat.sub_pos_of_lt hs)
  have hL := one_lt_pow₀ (by decide : 1<(2:ℕ)) hb.ne'
  have hle : G≤2^b-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hL) hGM
  have hne : G≠1 := by
    intro h1
    rw [h1] at hpG
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpG)
  have hstrict : G≠2^b-1 := by
    intro hfull
    rw [hfull,Nat.sub_add_cancel (Nat.one_le_pow b 2 (by decide))] at hpG
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpG))
  exact ⟨by omega,lt_of_le_of_ne hle hstrict,hpG⟩

/-- If 2^b−1 is prime, the global order b times a positive power of
an odd prime is impossible. The Mersenne number need not be known to
divide the predecessor, and the number of local orders is unrestricted. -/
theorem no_mersenne_prime_index {s j b p a : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hb : (2^b-1:ℕ).Prime) (hp : p.Prime) (hp2 : p≠2) (ha : 0<a) :
    orderOf (2:ZMod (s-1))≠b*p^a := by
  intro hd
  have hroot := root_test hs h
  rw [Nat.sub_add_cancel hs.le] at hroot
  have hpd : p∣orderOf (2:ZMod (s-1)) := by
    rw [hd]
    exact (dvd_pow_self p ha.ne').trans (dvd_mul_left _ _)
  have hps := hp.dvd_of_dvd_pow (hpd.trans ((order_test (s-1) (s^j)).mpr hroot))
  have hbpos : 0<b := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hb
    exact Nat.not_prime_zero hb
  obtain ⟨h1,hsm,_⟩ := proper_gcd (a:=a) hs hbpos hp hp2 hps (by rw [hd])
  rcases (Nat.dvd_prime hb).mp (Nat.gcd_dvd_right (s-1) (2^b-1)) with ht|ht
  · exact (Nat.ne_of_gt h1) ht
  · exact (Nat.ne_of_lt hsm) ht

#print axioms proper_gcd
#print axioms no_mersenne_prime_index

end HaslerH1OddExtension
