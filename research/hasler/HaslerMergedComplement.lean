import HaslerMergedLadder
open private h2_cofactor_lower from HaslerMergedLadder

namespace HaslerPartial

/-- A non-power-of-two dyadic candidate cannot have a large two-adic
exponent relative to its predecessor order exponent.  The complementary
Mersenne divisor is 1 modulo 2^a and is not 1. -/
theorem h2_complement_bound {k t a : ℕ} (hk : 1 < k)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (ha : 2^a ∣ k) (hn : ¬ ∃ s : ℕ, k = 2^s) :
    (k-1)*(2^a+1)+1 ≤ 2^(2^t) := by
  let D : ℕ := 2^t
  let A : ℕ := 2^a
  change A ∣ k at ha
  change (k-1)*(A+1)+1 ≤ 2^D
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hApos : 0 < A := by dsimp [A]; positivity
  have hpow : 1 < (2:ℕ)^D := one_lt_pow₀ (by decide) hDpos.ne'
  have hm : k-1 ∣ 2^D-1 := predecessor_dvd_mersenne_of_dyadic_order ht (le_refl t)
  have hkle : k ≤ 2^D := by
    have h := Nat.le_of_dvd (by omega : 0 < 2^D-1) hm
    omega
  have had : a ≤ D := by
    by_contra! hh
    have hd : (2:ℕ)^(D+1) ∣ k := (pow_dvd_pow 2 (by omega : D+1 ≤ a)).trans ha
    have hle := Nat.le_of_dvd (by omega : 0 < k) hd
    rw [pow_succ] at hle
    omega
  have hAd : A ∣ 2^D := pow_dvd_pow 2 had
  obtain ⟨c,hc⟩ := hm
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hc
    omega
  have hc1 : c ≠ 1 := by
    intro he
    rw [he, mul_one] at hc
    apply hn
    exact ⟨D, by omega⟩
  have hkc : k*c = 2^D+(c-1) := by
    calc
      k*c = ((k-1)+1)*c := by rw [Nat.sub_add_cancel hk.le]
      _ = (k-1)*c+c := by rw [Nat.add_mul, one_mul]
      _ = 2^D+(c-1) := by omega
  have hdif : A ∣ k*c-2^D := Nat.dvd_sub (ha.trans (dvd_mul_right k c)) hAd
  have he : k*c-2^D = c-1 := by omega
  rw [he] at hdif
  have hcle : A ≤ c-1 := Nat.le_of_dvd (by omega) hdif
  have hprod := Nat.mul_le_mul_left (k-1) (show A+1 ≤ c by omega)
  omega

/-- For any H2 counterexample, the two-adic exponent a satisfies
2*a < 2^t, without using either successor order test. -/
theorem h2_two_adic_exponent_strict {k t a : ℕ} (hk : 1 < k)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (ha : 2^a ∣ k) (hn : ¬ ∃ s : ℕ, k = 2^s) :
    2*a < 2^t := by
  have hb := h2_complement_bound hk ht ha hn
  let A : ℕ := 2^a
  change (k-1)*(A+1)+1 ≤ 2^(2^t) at hb
  have hApos : 0 < A := by dsimp [A]; positivity
  have hAk : A ≤ k := Nat.le_of_dvd (by omega) ha
  have hne : k ≠ A := fun h => hn ⟨a,h⟩
  have hAkm : A ≤ k-1 := by omega
  have hprod := Nat.mul_le_mul_right (A+1) hAkm
  have hstrict : A*A < 2^(2^t) := by nlinarith only [hprod,hb,hApos]
  by_contra! hh
  have hd : (2:ℕ)^(2^t) ∣ 2^(a+a) := pow_dvd_pow 2 (by omega)
  have hle := Nat.le_of_dvd (by positivity : 0 < (2:ℕ)^(a+a)) hd
  rw [pow_add] at hle
  change 2^(2^t) ≤ A*A at hle
  omega

end HaslerPartial

#print axioms HaslerPartial.h2_complement_bound
#print axioms HaslerPartial.h2_two_adic_exponent_strict

namespace HaslerPartial

/-- Second-order congruence for the complementary Mersenne divisor.
This is a purely algebraic consequence of the factorization. -/
theorem h2_complement_second_congruence {k D A c : ℕ}
    (hk : 1 < k) (hD : 0 < D) (ha : A ∣ k)
    (hN : A*A ∣ (2:ℕ)^D) (hc : 2^D-1 = (k-1)*c) :
    c ≡ k+1 [MOD A*A] := by
  have hp : 1 < (2:ℕ)^D := one_lt_pow₀ (by decide) hD.ne'
  have hkc : k*c+1 = 2^D+c := by
    have he : k*c = (k-1)*c+c := by
      calc
        k*c = ((k-1)+1)*c := by rw [Nat.sub_add_cancel hk.le]
        _ = (k-1)*c+c := by rw [Nat.add_mul, one_mul]
    omega
  have heq : c + 2^D*(k+1) = (k+1)+k*k*c := by
    have h := congrArg (fun x : ℕ => x*(k+1)) hkc
    nlinarith only [hkc,h]
  have hzero : (2:ℕ)^D ≡ 0 [MOD A*A] := Nat.modEq_zero_iff_dvd.mpr hN
  have hl : c+2^D*(k+1) ≡ c [MOD A*A] := by
    simpa [Nat.add_comm] using (hzero.mul_right (k+1)).add_right c
  have hkk : A*A ∣ k*k*c := (Nat.mul_dvd_mul ha ha).trans (dvd_mul_right (k*k) c)
  have hzero' : k*k*c ≡ 0 [MOD A*A] := Nat.modEq_zero_iff_dvd.mpr hkk
  have hr : (k+1)+k*k*c ≡ k+1 [MOD A*A] := by
    simpa [Nat.add_comm] using hzero'.add_right (k+1)
  rw [heq] at hl
  exact hl.symm.trans hr

/-- If the odd cofactor is smaller than the two-power part, the complement
forces the stronger strict bound 3*a < 2^t. No successor test is needed. -/
theorem h2_threefold_exponent_bound {k t a m : ℕ} (hk : 1 < k)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (hkm : k = 2^a*m) (hm : 1 < m) (hma : m < 2^a)
    (hn : ¬ ∃ s : ℕ, k = 2^s) : 3*a < 2^t := by
  let A : ℕ := 2^a
  let D : ℕ := 2^t
  change k = A*m at hkm
  change m < A at hma
  change 3*a < D
  have hA : 1 < A := by omega
  have hD : 0 < D := by dsimp [D]; positivity
  have ha : A ∣ k := ⟨m,hkm⟩
  have h2a : 2*a < D := h2_two_adic_exponent_strict hk ht ha hn
  have hN : A*A ∣ (2:ℕ)^D := by
    dsimp [A]
    rw [← pow_add]
    exact pow_dvd_pow 2 (by omega)
  have hM : k-1 ∣ 2^D-1 := predecessor_dvd_mersenne_of_dyadic_order ht (le_refl t)
  obtain ⟨c,hc⟩ := hM
  have hpow : 1 < (2:ℕ)^D := one_lt_pow₀ (by decide) hD.ne'
  have hcon := h2_complement_second_congruence hk hD ha hN hc
  have hmul := Nat.mul_le_mul_left A (show m+1 ≤ A by omega)
  rw [Nat.mul_add, Nat.mul_one, ← hkm] at hmul
  have hklt : k+1 < A*A := by omega
  have hcl : A*A ≤ c := by
    by_contra! hlt
    change c % (A*A) = (k+1) % (A*A) at hcon
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hklt] at hcon
    have hkc : k*c+1 = 2^D+c := by
      have he : k*c = (k-1)*c+c := by
        calc
          k*c = ((k-1)+1)*c := by rw [Nat.sub_add_cancel hk.le]
          _ = (k-1)*c+c := by rw [Nat.add_mul, one_mul]
      omega
    rw [hcon] at hkc
    have he : 2^D = k*k := by nlinarith only [hkc]
    have hd : k ∣ 2^D := by rw [he]; exact dvd_mul_right k k
    obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact hn ⟨s,hs⟩
  have hkmul := Nat.mul_le_mul_left A (show 2 ≤ m by omega)
  rw [← hkm] at hkmul
  have hprod := Nat.mul_le_mul (show A ≤ k-1 by omega) hcl
  have hstrict : A*(A*A) < 2^D := by omega
  by_contra! hh
  have hd : (2:ℕ)^D ∣ 2^(a+(a+a)) := pow_dvd_pow 2 (by omega)
  have hle := Nat.le_of_dvd (by positivity : 0 < (2:ℕ)^(a+(a+a))) hd
  rw [pow_add 2 a (a+a), pow_add 2 a a] at hle
  change 2^D ≤ A*(A*A) at hle
  omega

end HaslerPartial

#print axioms HaslerPartial.h2_complement_second_congruence
#print axioms HaslerPartial.h2_threefold_exponent_bound

namespace HaslerPartial

/-- Euclidean division of the predecessor order exponent gives a small-base
congruence. The odd cofactor must be large enough that this congruence is
not an equality of a positive odd power and a power of two. -/
theorem h2_exponent_quotient_gap {k D a m b r : ℕ}
    (hk : 1 < k) (hkm : k = 2^a*m) (hm : 1 < m) (ho : Odd m)
    (hb : 0 < b) (hr : r < a) (he : D = a*b+r)
    (hd : k-1 ∣ 2^D-1) : k-1+2^r ≤ m^b := by
  have hbase : k ≡ 1 [MOD k-1] :=
    (Nat.modEq_of_dvd' hk.le (dvd_refl (k-1))).symm
  have hperiod : (2:ℕ)^D ≡ 1 [MOD k-1] :=
    (Nat.modEq_of_dvd' (Nat.one_le_pow D 2 (by decide)) hd).symm
  have hprod : (2:ℕ)^D*m^b = k^b*2^r := by
    rw [he, pow_add, pow_mul, hkm, mul_pow]
    ring
  have h1 := hperiod.mul_right (m^b)
  rw [hprod, one_mul] at h1
  have h2 := (hbase.pow b).mul_right (2^r)
  rw [one_pow, one_mul] at h2
  have hc := h1.symm.trans h2
  have hpow : (2:ℕ)^r < 2^a := by
    have hh := Nat.le_of_dvd (by positivity : 0 < (2:ℕ)^a)
      (pow_dvd_pow 2 (show r+1 ≤ a by omega))
    rw [pow_succ] at hh
    have hp : 0 < (2:ℕ)^r := by positivity
    omega
  have hkmul := Nat.mul_le_mul_left (2^a) (show 2 ≤ m by omega)
  rw [← hkm] at hkmul
  have hrlt : (2:ℕ)^r < k-1 := by omega
  have hneq : m^b ≠ (2:ℕ)^r := by
    intro h
    by_cases hz : r = 0
    · rw [hz, pow_zero] at h
      have hp : 1 < m^b := one_lt_pow₀ hm hb.ne'
      omega
    · have hv : 2 ∣ m^b := by
        rw [h]
        exact dvd_pow_self 2 hz
      exact (show Odd (m^b) from ho.pow).not_two_dvd_nat hv
  change m^b % (k-1) = (2:ℕ)^r % (k-1) at hc
  rw [Nat.mod_eq_of_lt hrlt] at hc
  have hquot := Nat.div_add_mod (m^b) (k-1)
  rw [hc] at hquot
  have hq : 0 < m^b / (k-1) := by
    by_cases hpos : 0 < m^b / (k-1)
    · exact hpos
    · have hz' : m^b / (k-1) = 0 :=
        le_antisymm (le_of_not_gt hpos) (Nat.zero_le _)
      rw [hz', mul_zero, zero_add] at hquot
      exact False.elim (hneq hquot.symm)
  have hle := Nat.mul_le_mul_left (k-1) (show 1 ≤ m^b / (k-1) by omega)
  rw [mul_one] at hle
  omega

/-- H2 forces the odd part to grow at least as fast as the reciprocal
exponent quotient permits. -/
theorem h2_odd_part_quotient_bound {k t a m : ℕ}
    (hk : 1 < k) (ha : 0 < a) (hkm : k = 2^a*m)
    (hm : 1 < m) (ho : Odd m)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (hn : ¬ ∃ s : ℕ, k = 2^s) :
    k-1+2^(2^t%a) ≤ m^(2^t/a) := by
  have hd := predecessor_dvd_mersenne_of_dyadic_order ht (le_refl t)
  have h2a := h2_two_adic_exponent_strict hk ht (show 2^a ∣ k from ⟨m,hkm⟩) hn
  exact h2_exponent_quotient_gap hk hkm hm ho
    (Nat.div_pos (by omega : a ≤ 2^t) ha) (Nat.mod_lt _ ha)
    (Nat.div_add_mod (2^t) a).symm hd

/-- A logarithmic upper bound on the odd part gives a quadratic upper bound
on the dyadic valuation, uniformly in the predecessor order. -/
theorem h2_quadratic_exponent_bound {k t a m B : ℕ}
    (hk : 1 < k) (ha : 0 < a) (hkm : k = 2^a*m)
    (hm : 1 < m) (ho : Odd m) (hB : m ≤ 2^B)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (hn : ¬ ∃ s : ℕ, k = 2^s) : a*a < B*2^t := by
  have hb := h2_odd_part_quotient_bound hk ha hkm hm ho ht hn
  let b := 2^t/a
  change k-1+2^(2^t%a) ≤ m^b at hb
  have hpow := pow_le_pow_left' hB b
  rw [← pow_mul] at hpow
  have hr : 0 < (2:ℕ)^(2^t%a) := by positivity
  have hAk := Nat.mul_le_mul_left (2^a) (show 2 ≤ m by omega)
  rw [← hkm] at hAk
  have hA : 0 < (2:ℕ)^a := by positivity
  have hstrict : (2:ℕ)^a < 2^(B*b) := by omega
  have hab : a < B*b := by
    by_contra! hh
    have hle := Nat.le_of_dvd hA (pow_dvd_pow 2 hh)
    omega
  have hmul := mul_lt_mul_of_pos_left hab ha
  have hdiv : a*b ≤ 2^t := by
    have hd := Nat.div_add_mod (2^t) a
    change a*b+2^t%a = 2^t at hd
    omega
  have hfinal := Nat.mul_le_mul_left B hdiv
  calc
    a*a < a*(B*b) := hmul
    _ = B*(a*b) := by ring
    _ ≤ B*2^t := hfinal

end HaslerPartial

#print axioms HaslerPartial.h2_exponent_quotient_gap
#print axioms HaslerPartial.h2_odd_part_quotient_bound
#print axioms HaslerPartial.h2_quadratic_exponent_bound

namespace HaslerPartial

/-- Cancel the odd part in the quotient gap. Strictness follows from
parity, so this improves the quadratic exponent bound uniformly. -/
theorem h2_quotient_cancel_odd_part {k t a m : ℕ}
    (hk : 1 < k) (ha : 0 < a) (hkm : k = 2^a*m)
    (hm : 1 < m) (ho : Odd m)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (hn : ¬ ∃ s : ℕ, k = 2^s) :
    (2:ℕ)^a < m^(2^t/a-1) := by
  let b : ℕ := 2^t/a
  have hb := h2_odd_part_quotient_bound hk ha hkm hm ho ht hn
  change k-1+2^(2^t%a) ≤ m^b at hb
  have hr : 0 < (2:ℕ)^(2^t%a) := by positivity
  have hle : k ≤ m^b := by omega
  have htwo : 2 ∣ k := by
    have hd : (2:ℕ)^1 ∣ 2^a := pow_dvd_pow 2 (by omega)
    have hA : (2:ℕ)^a ∣ k := ⟨m,hkm⟩
    simpa using hd.trans hA
  have hne : m^b ≠ k := by
    intro he
    have hd : 2 ∣ m^b := by rw [he]; exact htwo
    exact (show Odd (m^b) from ho.pow).not_two_dvd_nat hd
  have hstrict : k < m^b := by omega
  have hbpos : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hbzero
    rw [hbzero,pow_zero] at hstrict
    exact (Nat.not_lt_of_ge (Nat.le_of_lt hk)) hstrict
  have hpow : m^b = m^(b-1)*m := by
    calc
      m^b = m^(b-1+1) := congrArg (fun j : ℕ => m^j) (by omega)
      _ = m^(b-1)*m := pow_succ m (b-1)
  change (2:ℕ)^a < m^(b-1)
  by_contra! hbad
  have hx := Nat.mul_le_mul_right m hbad
  rw [← hpow,← hkm] at hx
  omega

/-- A sharper bound for the exponent quotient, retaining the cancelled
factor of m rather than discarding it in the logarithmic estimate. -/
theorem h2_quotient_exponent_strict {k t a m B : ℕ}
    (hk : 1 < k) (ha : 0 < a) (hkm : k = 2^a*m)
    (hm : 1 < m) (ho : Odd m) (hB : m ≤ 2^B)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (hn : ¬ ∃ s : ℕ, k = 2^s) :
    a < B*(2^t/a-1) := by
  have h := h2_quotient_cancel_odd_part hk ha hkm hm ho ht hn
  have hpow := pow_le_pow_left' hB (2^t/a-1)
  rw [← pow_mul] at hpow
  by_contra! hbad
  have hrev := Nat.le_of_dvd (by positivity : 0 < (2:ℕ)^a)
    (pow_dvd_pow 2 hbad)
  omega

/-- Strengthened quadratic bound with the extra linear term B*a. -/
theorem h2_quadratic_exponent_bound_sharp {k t a m B : ℕ}
    (hk : 1 < k) (ha : 0 < a) (hkm : k = 2^a*m)
    (hm : 1 < m) (ho : Odd m) (hB : m ≤ 2^B)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (hn : ¬ ∃ s : ℕ, k = 2^s) :
    a*a+B*a < B*2^t := by
  let b : ℕ := 2^t/a
  have h := h2_quotient_exponent_strict hk ha hkm hm ho hB ht hn
  change a < B*(b-1) at h
  have hb : 0 < b := by
    by_contra! hz
    have hz' : b-1 = 0 := by omega
    rw [hz',mul_zero] at h
    omega
  have he : B*(b-1)+B = B*b := by
    calc
      B*(b-1)+B = B*(b-1+1) := by rw [Nat.mul_add,mul_one]
      _ = B*b := congrArg (fun x : ℕ => B*x) (by omega)
  have hlt : a+B < B*b := by omega
  have hmul := mul_lt_mul_of_pos_left hlt ha
  have hd := Nat.div_add_mod (2^t) a
  change a*b+2^t%a = 2^t at hd
  have hfinal := Nat.mul_le_mul_left B (show a*b ≤ 2^t by omega)
  calc
    a*a+B*a = a*(a+B) := by ring
    _ < a*(B*b) := hmul
    _ = B*(a*b) := by ring
    _ ≤ B*2^t := hfinal

/-- Integer-rounded form of the sharpened exponent constraint. -/
theorem h2_quotient_floor_bound {k t a m B : ℕ}
    (hk : 1 < k) (ha : 0 < a) (hkm : k = 2^a*m)
    (hm : 1 < m) (ho : Odd m) (hB : m ≤ 2^B)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (hn : ¬ ∃ s : ℕ, k = 2^s) :
    a*(a/B+2) ≤ 2^t := by
  let b : ℕ := 2^t/a
  have h := h2_quotient_exponent_strict hk ha hkm hm ho hB ht hn
  change a < B*(b-1) at h
  have hb : 0 < b := by
    by_contra! hz
    have hz' : b-1 = 0 := by omega
    rw [hz',mul_zero] at h
    omega
  have hfloor : a/B+2 ≤ b := by
    by_contra! hbad
    have hle := Nat.mul_le_mul_left B (show b-1 ≤ a/B by omega)
    have hrem := Nat.div_add_mod a B
    omega
  have hmul := Nat.mul_le_mul_left a hfloor
  have hd := Nat.div_add_mod (2^t) a
  change a*b+2^t%a = 2^t at hd
  omega

end HaslerPartial

#print axioms HaslerPartial.h2_quotient_cancel_odd_part
#print axioms HaslerPartial.h2_quotient_exponent_strict
#print axioms HaslerPartial.h2_quadratic_exponent_bound_sharp
#print axioms HaslerPartial.h2_quotient_floor_bound

namespace HaslerPartial

/-- The cofactor of a maximal-order prime contains all of 255. -/
theorem h2_maximal_prime_cofactor_255 {k t q r : ℕ}
    (hk : 1 < k) (ht5 : 5 ≤ t)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hq : q.Prime) (hqo : orderOf (2 : ZMod q) = 2^t)
    (hr : k-1 = q*r) : 255 ∣ r := by
  have hg := h2_prime_order_gap hq ht5 hqo
  have h32 : (32:ℕ) ≤ 2^t := Nat.le_of_dvd (by positivity)
    (show (2:ℕ)^5 ∣ 2^t from pow_dvd_pow 2 ht5)
  have hq255 : ¬ q ∣ 255 := by
    intro hd
    have hd' : q ∣ (3*5)*17 := by simpa using hd
    rcases hq.dvd_mul.mp hd' with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have hle := Nat.le_of_dvd (by decide : 0 < (3:ℕ)) h
        omega
      · have hle := Nat.le_of_dvd (by decide : 0 < (5:ℕ)) h
        omega
    · have hle := Nat.le_of_dvd (by decide : 0 < (17:ℕ)) h
      omega
  have hd := h2_predecessor_dvd_255 hk ht5 ht hdk
  rw [hr] at hd
  exact (hq.coprime_iff_not_dvd.mpr hq255).symm.dvd_mul_left.mp hd

/-- Rounding the dyadic order exponent up to a multiple of eight
strengthens the lower bound on the cofactor. -/
theorem h2_maximal_prime_cofactor_rounded {k t q r e : ℕ}
    (hk : 1 < k) (ht5 : 5 ≤ t)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hq : q.Prime) (hqo : orderOf (2 : ZMod q) = 2^t)
    (hr : k-1 = q*r) (he : e ≤ 7) (he8 : 8 ∣ t+e) :
    2^(t+e) ≤ r+1 := by
  have hr255 := h2_maximal_prime_cofactor_255 hk ht5 ht hdk hq hqo hr
  have hdq := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans
    (h2_prime_extra_two hq (by omega : 3 ≤ t) hqo)
  have hqmod : 1 ≡ q [MOD 2^t] := Nat.modEq_of_dvd' hq.pos hdq
  have hkb : k = q*r+1 := by omega
  have hbmod : q*r+1 ≡ r+1 [MOD 2^t] := by
    simpa using (hqmod.symm.mul_right r).add_right 1
  have hz : k ≡ 0 [MOD 2^t] := Nat.modEq_zero_iff_dvd.mpr hdk
  rw [hkb] at hz
  obtain ⟨j,hj⟩ := Nat.modEq_zero_iff_dvd.mp (hbmod.symm.trans hz)
  have hrmod : r ≡ 0 [MOD 255] := Nat.modEq_zero_iff_dvd.mpr hr255
  have hjmod : 2^t*j ≡ 1 [MOD 255] := by
    rw [← hj]
    simpa using hrmod.add_right 1
  obtain ⟨u,hu⟩ := he8
  have hdiv : 255 ∣ (2:ℕ)^(t+e)-1 := by
    rw [hu,pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one (2^8) u
  have hpow : 2^t*2^e ≡ 1 [MOD 255] := by
    rw [← pow_add]
    exact (Nat.modEq_of_dvd' (Nat.one_le_pow (t+e) 2 (by decide)) hdiv).symm
  have hleft : (2^t*j)*2^e ≡ 2^e [MOD 255] := by
    simpa using hjmod.mul_right (2^e)
  have hright : (2^t*2^e)*j ≡ j [MOD 255] := by
    simpa using hpow.mul_right j
  have hjres : j ≡ 2^e [MOD 255] := by
    have hsame : (2:ℕ)^t*j*2^e = 2^t*2^e*j := by ring
    rw [hsame] at hleft
    exact hright.symm.trans hleft
  have he128 : (2:ℕ)^e ≤ 128 := Nat.le_of_dvd (by decide)
    (show (2:ℕ)^e ∣ 2^7 from pow_dvd_pow 2 he)
  change j % 255 = 2^e % 255 at hjres
  rw [Nat.mod_eq_of_lt (by omega : (2:ℕ)^e < 255)] at hjres
  have hjle : (2:ℕ)^e ≤ j := by
    rw [← hjres]
    exact Nat.mod_le _ _
  rw [hj,pow_add]
  exact Nat.mul_le_mul_left _ hjle

/-- Two maximal-order prime factors, counted with multiplicity,
force a cubic lower bound. -/
theorem h2_two_maximal_prime_factors_cubic {k t q p : ℕ}
    (hk : 1 < k) (ht5 : 5 ≤ t) (hdk : 2^t ∣ k)
    (hq : q.Prime) (hp : p.Prime)
    (hqo : orderOf (2 : ZMod q) = 2^t)
    (hpo : orderOf (2 : ZMod p) = 2^t)
    (hqp : q*p ∣ k-1) :
    36*(2^t)^3 ≤ k+24*(2^t)^2+11*2^t := by
  have hqg := h2_prime_order_gap hq ht5 hqo
  have hpg := h2_prime_order_gap hp ht5 hpo
  have hqd := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans
    (h2_prime_extra_two hq (by omega : 3 ≤ t) hqo)
  have hpd := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans
    (h2_prime_extra_two hp (by omega : 3 ≤ t) hpo)
  have hqm : 1 ≡ q [MOD 2^t] := Nat.modEq_of_dvd' hq.pos hqd
  have hpm : 1 ≡ p [MOD 2^t] := Nat.modEq_of_dvd' hp.pos hpd
  have hprod1 : 1 < q*p := by
    have h := Nat.mul_le_mul hq.two_le hp.two_le
    omega
  have hprodm : 1 ≡ q*p [MOD 2^t] := by simpa using hqm.mul hpm
  have hprodd := (Nat.modEq_iff_dvd' hprod1.le).mp hprodm
  obtain ⟨r,hr⟩ := hqp
  have hlow := h2_cofactor_lower hk hprod1 hr hdk hprodd
  let D : ℕ := 2^t
  change 6*D+1 ≤ q at hqg
  change 6*D+1 ≤ p at hpg
  change D ≤ r+1 at hlow
  change 36*D^3 ≤ k+24*D^2+11*D
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hqg hpg) (show D-1 ≤ r by omega)
  have he : D-1+1 = D := by omega
  have hprod' : (6*D+1)*(6*D+1)*D ≤ q*p*r+(6*D+1)*(6*D+1) := by
    calc
      (6*D+1)*(6*D+1)*D = (6*D+1)*(6*D+1)*(D-1)+(6*D+1)*(6*D+1) := by
        calc
          _ = (6*D+1)*(6*D+1)*(D-1+1) := congrArg (fun x : ℕ => (6*D+1)*(6*D+1)*x) he.symm
          _ = _ := by ring
      _ ≤ _ := Nat.add_le_add_right hprod _
  have hkprod : k = q*p*r+1 := by omega
  nlinarith only [hprod',hkprod]

end HaslerPartial

#print axioms HaslerPartial.h2_maximal_prime_cofactor_255
#print axioms HaslerPartial.h2_maximal_prime_cofactor_rounded
#print axioms HaslerPartial.h2_two_maximal_prime_factors_cubic
