import HaslerMergedLadder
import HaslerOrderInterface

namespace HaslerSuccessorReciprocity

open private order_test from HaslerOrderInterface
open private two_power_order_from_neg_one parity_four_dvd_square_successor_prime from HaslerQuadraticGap

/-- With at most two factors of 2 in q-1, a prime outside 15 needs an
odd local order prime, drawn from the cofactor of k. -/
private theorem odd_order_witness {q k a m : ℕ} (hq : q.Prime) (hk : 0 < k)
    (he : k = 2^a*m) (h8 : ¬8 ∣ q-1) (h15 : ¬q ∣ 15)
    (hd : orderOf (2 : ZMod q) ∣ k) :
    ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ l ∣ orderOf (2 : ZMod q) ∧ l ∣ q-1 := by
  let d := orderOf (2 : ZMod q)
  let : Fact q.Prime := ⟨hq⟩
  have hdq : d ∣ q-1 := by
    apply ZMod.orderOf_dvd_card_sub_one
    intro hz
    have hh := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hz,zero_pow hk.ne'] at hh
    exact zero_ne_one hh
  have hnot : ¬ ∀ l : ℕ, l.Prime → l ∣ d → l = 2 := by
    intro hall
    obtain ⟨i,hi⟩ : ∃ i, d = 2^i :=
      ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.pos_of_dvd_of_pos hd hk).ne' (fun hp h => hall _ hp h)⟩
    have hle : i ≤ 2 := by
      by_contra! hbad
      exact h8 ((pow_dvd_pow 2 (by omega : 3 ≤ i)).trans (hi ▸ hdq))
    have h4 : d ∣ 2^2 := by rw [hi]; exact pow_dvd_pow 2 hle
    exact h15 ((order_test q 4).mp h4)
  push Not at hnot
  obtain ⟨l,hl,hld,hl2⟩ := hnot
  rcases hl.dvd_mul.mp (he ▸ hld.trans hd) with hlpow|hlm
  · exact (hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow hlpow))).elim
  · exact ⟨l,hl,hlm,hld,hld.trans hdq⟩

/-- A prime 5 modulo 8 in the quadratic successor detects two distinct
odd primes in m when the exponent of 2 in k is even. One is visible in
the order of 2 at q. The other sees q as a quadratic nonresidue. -/
theorem two_distinct_at_quadratic {k t a m q : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (hm : Odd m) (he : k = 2^a*m) (ha : Even a)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hquad : orderOf (2 : ZMod (k^2+1)) ∣ k)
    (hq : q.Prime) (hq8 : q%8 = 5) (hqn : q ∣ k^2+1) :
    ∃ p l : ℕ, p.Prime ∧ l.Prime ∧ p ∣ m ∧ l ∣ m ∧ p ≠ l ∧
      jacobiSym (q : ℤ) p = -1 ∧ ¬p ∣ q-1 ∧ l ∣ orderOf (2 : ZMod q) := by
  have h255 := HaslerPartial.h2_predecessor_dvd_255 hk ht hd hdk
  have hk5 : k ≡ 1 [MOD 5] := (Nat.modEq_of_dvd' hk.le ((by decide : 5 ∣ 255).trans h255)).symm
  have h15 : ¬q ∣ 15 := by
    intro h
    rcases hq.dvd_mul.mp (show q ∣ 3*5 from h) with h3|h5
    · have hh := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
    · have hq5 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h5
      subst q
      have hh := (hk5.pow 2).add_right 1
      have hz := Nat.modEq_zero_iff_dvd.mpr hqn
      exact (by decide : ¬ 0 ≡ 1^2+1 [MOD 5]) (hz.symm.trans hh)
  have hlq := (order_test q k).mpr (hqn.trans ((order_test _ _).mp hquad))
  obtain ⟨l,hl,hlm,hlo,hlq'⟩ := odd_order_witness hq (by omega) he (by omega) h15 hlq
  let : Fact q.Prime := ⟨hq⟩
  have hqgt : 2 < q := by omega
  have hns : ¬IsSquare (m : ZMod q) := by
    rintro ⟨z,hz⟩
    obtain ⟨b,hb⟩ := ha
    have hkm : (k : ZMod q) = ((2:ZMod q)^b*z)^2 := by
      rw [he,hb,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hz,pow_add]; ring
    have hzero := (ZMod.natCast_eq_zero_iff _ q).mpr hqn
    push_cast at hzero
    rw [hkm] at hzero
    have hneg : ((2:ZMod q)^b*z)^(2^2) = -1 := by linear_combination hzero
    have h8 := two_power_order_from_neg_one hq hqgt hneg
    change 8 ∣ q-1 at h8
    omega
  have hj : jacobiSym (q : ℤ) m = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega : q%4 = 1) hm]
    exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa only [Int.cast_natCast] using hns)
  obtain ⟨p,hp,hpm,hjp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have hnp : ¬p ∣ q-1 := by
    rintro ⟨v,hv⟩
    have heq : q = p*v+1 := by have := hq.pos; omega
    have hmod : (q : ℤ) % p = 1 % (p : ℤ) := by
      rw [heq]; push_cast; simp [Int.add_emod]
    rw [jacobiSym.mod_left' hmod,jacobiSym.one_left] at hjp
    contradiction
  exact ⟨p,l,hp,hl,hpm,hlm,fun heq => hnp (heq ▸ hlq'),hjp,hnp,hlo⟩

/-- Every prime in the quadratic successor is 1 modulo 8 throughout
the entire prime-power cofactor branch with even two-adic valuation. -/
theorem prime_power_quadratic {k t a p e q : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : k = 2^a*p^e) (ha : Even a)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hquad : orderOf (2 : ZMod (k^2+1)) ∣ k)
    (hq : q.Prime) (hqn : q ∣ k^2+1) : q%8 = 1 := by
  have h4k : 2 ∣ k := (pow_dvd_pow 2 (by omega : 1 ≤ t)).trans hdk
  have hqe : q ≠ 2 := by
    rintro rfl
    have h2 := h4k.trans (dvd_pow_self k (by decide : 2 ≠ 0))
    omega
  have h4 := parity_four_dvd_square_successor_prime hq hqe hqn
  by_contra hn
  obtain ⟨r,l,hr,hl,hrp,hlp,hrl,_⟩ := two_distinct_at_quadratic hk ht
    (show Odd (p^e) from (hp.odd_of_ne_two hp2).pow) he ha hd hdk hquad hq (by have := hq.pos; omega) hqn
  exact hrl (((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrp)).trans
    ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hlp)).symm)

/-- For a prime-power odd part, every linear successor prime that is 3
modulo 4 must obey both the order test and the reciprocity sign. -/
theorem linear_sign {k t a p e q : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : k = 2^a*p^e)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hplus : orderOf (2 : ZMod (k+1)) ∣ k)
    (hq : q.Prime) (hq4 : q%4 = 3) (hqn : q ∣ k+1) :
    p ∣ orderOf (2 : ZMod q) ∧
      (if q%8 = 7 then (1:ℤ) else -1)^a *
        (if p^e%4 = 3 then (-1:ℤ) else 1) = -1 := by
  have h255 := HaslerPartial.h2_predecessor_dvd_255 hk ht hd hdk
  have h15 : ¬q ∣ 15 := by
    intro hh
    rcases hq.dvd_mul.mp (show q ∣ 3*5 from hh) with h3|h5
    · have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
      subst q
      have h3k := (by decide : 3 ∣ 255).trans h255
      omega
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h5
      omega
  obtain ⟨l,hl,hlp,hlo,hlq⟩ := odd_order_witness hq (by omega) he (by omega) h15
    ((order_test q k).mpr (hqn.trans ((order_test _ _).mp hplus)))
  have heq := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hlp)
  subst l
  refine ⟨hlo,?_⟩
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have hm : Odd (p^e) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨v,hv⟩ := hlq
  have hjp : jacobiSym (q:ℤ) p = 1 := by
    have hmod : (q:ℤ)%p = 1%(p:ℤ) := by
      rw [show q = p*v+1 by have := hq.pos; omega]
      push_cast; simp [Int.add_emod]
    rw [jacobiSym.mod_left' hmod,jacobiSym.one_left]
  have hjm : jacobiSym (q:ℤ) (p^e) = 1 := by rw [jacobiSym.pow_right,hjp,one_pow]
  have hsign := jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hm) (Nat.odd_iff.mp hodd)
  simp only [hjm,hq4,and_true] at hsign
  have hkt : jacobiSym (k:ℤ) q = -1 := by
    obtain ⟨b,hb⟩ := hqn
    have hh : (k:ℤ)+1 = q*b := by exact_mod_cast hb
    have hmod : (k:ℤ)%q = (-1:ℤ)%q := by
      rw [show (k:ℤ) = (q:ℤ)*b+(-1) by omega]; simp [Int.add_emod]
    rw [jacobiSym.mod_left' hmod,jacobiSym.at_neg_one hodd,ZMod.χ₄_nat_eq_if_mod_four]
    simp [(Nat.odd_iff.mp hodd),hq4]
  have hj2 : jacobiSym 2 q = (if q%8 = 7 then (1:ℤ) else -1) := by
    rw [jacobiSym.at_two hodd,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [(Nat.odd_iff.mp hodd),show q%8 ≠ 1 by omega]
  rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.pow_left,hj2,
    ← hsign] at hkt
  exact hkt

/-- In the even-valuation case with m identically 1 modulo 4, every
linear successor prime is 1 modulo 4. -/
theorem prime_power_linear {k t a p e q : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : k = 2^a*p^e) (ha : Even a) (hm : p^e%4 = 1)
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hplus : orderOf (2 : ZMod (k+1)) ∣ k) (hq : q.Prime) (hqn : q ∣ k+1) :
    q%4 = 1 := by
  have h2 : 2 ∣ k := (pow_dvd_pow 2 (by omega : 1 ≤ t)).trans hdk
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have ho := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  by_contra hh
  have hs := (linear_sign hk ht hp hp2 he hd hdk hplus hq (by omega) hqn).2
  by_cases hr : q%8 = 7 <;> simp [hr,hm,ha.neg_one_pow] at hs

end HaslerSuccessorReciprocity
#print axioms HaslerSuccessorReciprocity.two_distinct_at_quadratic
#print axioms HaslerSuccessorReciprocity.prime_power_quadratic

#print axioms HaslerSuccessorReciprocity.linear_sign
#print axioms HaslerSuccessorReciprocity.prime_power_linear
