import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HaslerPartial

/-- Necessary conditions and the power-of-two case for Hasler's conjecture. -/
theorem even_of_divisibility {k : ℕ} (hk : 1 < k)
    (h : k ^ 4 - 1 ∣ 2 ^ k - 1) : Even k := by
  rcases Nat.even_or_odd k with he | ho
  · exact he
  have hleft : Even (k ^ 4 - 1) := Nat.Odd.sub_odd ho.pow odd_one
  have hright : Odd (2 ^ k - 1) := by
    exact Nat.Even.sub_odd (Nat.one_le_pow k 2 (by decide))
      (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : k ≠ 0))) odd_one
  exact (hright.not_two_dvd_nat (dvd_trans (even_iff_two_dvd.mp hleft) h)).elim

theorem pow_two_divisibility_iff {t : ℕ} :
    (2 ^ t) ^ 4 - 1 ∣ 2 ^ (2 ^ t) - 1 ↔ t * 4 ∣ 2 ^ t := by
  rw [← pow_mul]
  constructor
  · intro h
    have hrem := Nat.mod_eq_zero_of_dvd h
    rw [Nat.pow_sub_one_mod_pow_sub_one] at hrem
    have hzero : 2 ^ t % (t * 4) = 0 := by
      by_contra hne
      have hlt : 1 < 2 ^ (2 ^ t % (t * 4)) := by
        exact one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hne
      omega
    exact Nat.dvd_of_mod_eq_zero hzero
  · rintro ⟨j, hj⟩
    rw [hj, pow_mul 2 (t * 4) j]
    exact Nat.sub_one_dvd_pow_sub_one (2 ^ (t * 4)) j

theorem classification_of_power_two {t : ℕ}
    (h : (2 ^ t) ^ 4 - 1 ∣ 2 ^ (2 ^ t) - 1) : ∃ n : ℕ, 2 ≤ n ∧ t = 2 ^ n := by
  have h' := pow_two_divisibility_iff.mp h
  have ht : t ∣ 2 ^ t := dvd_trans (dvd_mul_right t 4) h'
  obtain ⟨n, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht
  refine ⟨n, ?_, rfl⟩
  by_contra hn
  interval_cases n <;> norm_num at h'

theorem sub_one_dvd_of_divisibility {k : ℕ} (h : k ^ 4 - 1 ∣ 2 ^ k - 1) :
    k - 1 ∣ 2 ^ k - 1 :=
  dvd_trans (Nat.sub_one_dvd_pow_sub_one k 4) h

theorem square_add_one_dvd_of_divisibility {k : ℕ}
    (h : k ^ 4 - 1 ∣ 2 ^ k - 1) : k ^ 2 + 1 ∣ 2 ^ k - 1 := by
  apply dvd_trans _ h
  refine ⟨k ^ 2 - 1, ?_⟩
  have hmul : (k ^ 2 + 1) * k ^ 2 = k ^ 4 + k ^ 2 := by ring
  rw [Nat.mul_sub_left_distrib, mul_one, hmul]
  omega

private theorem pow_two_eq_one_of_dvd {k q : ℕ} (h : q ∣ 2 ^ k - 1) :
    (2 : ZMod q) ^ k = 1 := by
  have hmod : 1 ≡ 2 ^ k [MOD q] := Nat.modEq_of_dvd' (Nat.one_le_pow k 2 (by decide)) h
  simpa using ((ZMod.natCast_eq_natCast_iff 1 (2 ^ k) q).mpr hmod).symm

private theorem mod_eight_of_prime_divisors (n : ℕ) (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q % 8 = 1 ∨ q % 8 = 7) :
    n % 8 = 1 ∨ n % 8 = 7 := by
  revert hn h
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq => exact fun _ h => h q hq (dvd_refl q)
  | mul a b iha ihb =>
      intro hab h
      have ha := iha (left_ne_zero_of_mul hab) fun q hq hd =>
        h q hq (dvd_trans hd (dvd_mul_right a b))
      have hb := ihb (right_ne_zero_of_mul hab) fun q hq hd =>
        h q hq (dvd_trans hd (dvd_mul_left b a))
      rw [Nat.mul_mod]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

theorem four_dvd_of_divisibility {k : ℕ} (hk : 1 < k)
    (h : k ^ 4 - 1 ∣ 2 ^ k - 1) : 4 ∣ k := by
  by_contra hn
  have hke := even_iff_two_dvd.mp (even_of_divisibility hk h)
  have hkmod : k % 4 = 2 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = 4 * j + 2 := ⟨k / 4, by omega⟩
  have hNmod : (k ^ 2 + 1) % 8 = 5 := by
    have hN : k ^ 2 + 1 = 8 * (2 * j ^ 2 + 2 * j) + 5 := by rw [hj]; ring
    omega
  have hN := mod_eight_of_prime_divisors (k ^ 2 + 1) (by positivity) ?_
  · omega
  intro q hq hd
  let : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hz := pow_two_eq_one_of_dvd (dvd_trans hd (square_add_one_dvd_of_divisibility h))
    have ht : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [ht, zero_pow (by omega : k ≠ 0)] at hz
    exact zero_ne_one hz
  apply (ZMod.exists_sq_eq_two_iff hq2).mp
  have hkq : (k : ZMod q) ^ 2 = -1 := by
    have hz : ((k ^ 2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    linear_combination hz
  have hpow := pow_two_eq_one_of_dvd (dvd_trans hd (square_add_one_dvd_of_divisibility h))
  have hz : ((2 : ZMod q) ^ (2 * j + 1)) ^ 2 = 1 := by
    rw [← pow_mul, show (2 * j + 1) * 2 = k by omega]
    exact hpow
  have hw : ((2 : ZMod q) ^ (j + 1)) ^ 2 = 2 * (2 : ZMod q) ^ (2 * j + 1) := by
    rw [← pow_mul, ← pow_succ', show (j + 1) * 2 = 2 * j + 1 + 1 by omega]
  rcases sq_eq_one_iff.mp hz with hz | hz
  · refine ⟨(2 : ZMod q) ^ (j + 1), ?_⟩
    rw [← pow_two, hw, hz, mul_one]
  · refine ⟨(k : ZMod q) * (2 : ZMod q) ^ (j + 1), ?_⟩
    rw [← pow_two, mul_pow, hkq, hw, hz]
    ring

theorem square_le_of_dvd_sub_one {k q d : ℕ} (hk : 1 < k) (hq : 1 < q)
    (hdiv : q ∣ k - 1) (hdk : d ∣ k) (hdq : d ∣ q - 1) : d ^ 2 ≤ k := by
  obtain ⟨b, hb⟩ := hdiv
  have hkb : k = q * b + 1 := by omega
  have hqmod : 1 ≡ q [MOD d] := Nat.modEq_of_dvd' (by omega) hdq
  have hbmod : q * b + 1 ≡ b + 1 [MOD d] := by
    simpa using (hqmod.symm.mul_right b).add_right 1
  have hdmod : k ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdk
  have hdb : d ∣ b + 1 := by
    rw [hkb] at hdmod
    exact Nat.modEq_zero_iff_dvd.mp (hbmod.symm.trans hdmod)
  have hdq' := Nat.le_of_dvd (by omega : 0 < q - 1) hdq
  have hdb' := Nat.le_of_dvd (Nat.succ_pos b) hdb
  have hprod := Nat.mul_le_mul (by omega : d + 1 ≤ q) (by omega : d - 1 ≤ b)
  cases d with
  | zero => simp
  | succ e =>
      simp only [Nat.succ_sub_one] at hprod ⊢
      nlinarith only [hkb, hprod]

theorem order_two_square_le {k q : ℕ} (hk : 1 < k) (hq : q.Prime)
    (hdiv : q ∣ k - 1) (h : k ^ 4 - 1 ∣ 2 ^ k - 1) :
    orderOf (2 : ZMod q) ^ 2 ≤ k := by
  let : Fact q.Prime := ⟨hq⟩
  have hpow' := pow_two_eq_one_of_dvd (dvd_trans hdiv (sub_one_dvd_of_divisibility h))
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hpow'
    exact zero_ne_one hpow'
  exact square_le_of_dvd_sub_one hk hq.one_lt hdiv (orderOf_dvd_of_pow_eq_one hpow')
    (ZMod.orderOf_dvd_card_sub_one hne)

theorem sub_one_dvd_reduced_mersenne {k p : ℕ} (hk : 1 < k) (hp : p.Prime)
    (hpk : p ∣ k) (hlarge : k < p ^ 2) (h : k ^ 4 - 1 ∣ 2 ^ k - 1) :
    k - 1 ∣ 2 ^ (k / p) - 1 := by
  obtain ⟨m, hkm⟩ := hpk
  have hdiv : k / p = m := by rw [hkm, Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv]
  -- A prime divisor of k - 1 has order dividing m and cannot divide this sum.
  let S : ℕ := ∑ i ∈ Finset.range p, ((2 : ℕ) ^ m) ^ i
  have hfact : S * (2 ^ m - 1) = 2 ^ k - 1 := by
    rw [hkm, mul_comm p m, pow_mul]
    exact geom_sum_mul_of_one_le (Nat.one_le_pow m 2 (by decide)) p
  have hcoprime : (k - 1).Coprime S := by
    by_contra hn
    obtain ⟨q, hq, hqk, hqS⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hpow := pow_two_eq_one_of_dvd (dvd_trans hqk (sub_one_dvd_of_divisibility h))
    let d := orderOf (2 : ZMod q)
    have hdpos : 0 < d := orderOf_pos_iff.mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, by omega, hpow⟩)
    have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one hpow
    have hdsmall : d ^ 2 ≤ k := order_two_square_le hk hq hqk h
    have hdnp : ¬ p ∣ d := by
      intro hpd
      have hle := Nat.le_of_dvd hdpos hpd
      exact (not_le_of_gt hlarge) ((pow_le_pow_left' hle 2).trans hdsmall)
    have hdm : d ∣ m := by
      rw [hkm] at hdk
      exact ((hp.coprime_iff_not_dvd.mpr hdnp).symm.dvd_mul_left).mp hdk
    have hpowe : (2 : ZMod q) ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hdm
    have hqp : q ∣ p := by
      have hz := (ZMod.natCast_eq_zero_iff S q).mpr hqS
      apply (ZMod.natCast_eq_zero_iff p q).mp
      simpa [S, hpowe] using hz
    have hqk' : q ∣ k := dvd_trans hqp ⟨m, hkm⟩
    have hq1 : q ∣ 1 := by
      have hpairsum : q ∣ k - 1 + 1 := by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hqk'
      exact (Nat.dvd_add_iff_right hqk).mpr hpairsum
    exact hq.not_dvd_one hq1
  have hdvd := sub_one_dvd_of_divisibility h
  rw [← hfact] at hdvd
  exact hcoprime.dvd_mul_left.mp hdvd

theorem le_mersenne_bound_of_large_prime {k p : ℕ} (hk : 1 < k) (hp : p.Prime)
    (hpk : p ∣ k) (hlarge : k < p ^ 2) (h : k ^ 4 - 1 ∣ 2 ^ k - 1) :
    k ≤ 2 ^ (k / p) := by
  have hdiv := sub_one_dvd_reduced_mersenne hk hp hpk hlarge h
  have ht : 1 < 2 ^ (k / p) := by
    have hp_le := Nat.le_of_dvd (by omega : 0 < k) hpk
    exact one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.div_pos hp_le hp.pos).ne'
  have hle := Nat.le_of_dvd (by omega : 0 < 2 ^ (k / p) - 1) hdiv
  omega

private theorem modEq_one_of_prime_divisors {m n : ℕ} (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q ≡ 1 [MOD m]) : n ≡ 1 [MOD m] := by
  revert hn h
  induction n using Nat.recOnMul with
  | zero => simp
  | one => intros; exact Nat.ModEq.rfl
  | prime q hq => exact fun _ h => h q hq (dvd_refl q)
  | mul a b iha ihb =>
      intro hab h
      have ha := iha (left_ne_zero_of_mul hab) fun q hq hd =>
        h q hq (dvd_trans hd (dvd_mul_right a b))
      have hb := ihb (right_ne_zero_of_mul hab) fun q hq hd =>
        h q hq (dvd_trans hd (dvd_mul_left b a))
      simpa using ha.mul hb

/-- Primes missing from the smaller Mersenne factor have order divisible by `p ^ (b + 1)`. -/
theorem gcd_mersenne_mod_prime_pow {n r p a b : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (hp : p.Prime) (hb : b < a) (hcp : n.Coprime p) (h : n ∣ 2 ^ (r * p ^ a) - 1) :
    n.gcd (2 ^ (r * p ^ b) - 1) ≡ n [MOD p ^ (b + 1)] := by
  let u := r * p ^ b
  let v := p ^ (a - b)
  let A := 2 ^ u - 1
  let S : ℕ := ∑ i ∈ Finset.range v, ((2 : ℕ) ^ u) ^ i
  let G := n.gcd A
  have huv : u * v = r * p ^ a := by
    dsimp [u, v]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hb.le]
  have hfact : S * A = 2 ^ (r * p ^ a) - 1 := by
    rw [← huv, pow_mul]
    exact geom_sum_mul_of_one_le (Nat.one_le_pow u 2 (by decide)) v
  obtain ⟨c, hc⟩ : G ∣ n := Nat.gcd_dvd_left _ _
  have hG : G ≠ 0 := by
    intro he
    exact hn (by simp [hc, he])
  have hcpos : c ≠ 0 := by
    intro he
    exact hn (by simp [hc, he])
  have hg : n ∣ S * G := dvd_mul_gcd_of_dvd_mul (hfact.symm ▸ h)
  have hcs : c ∣ S := by
    rw [hc, mul_comm S G, mul_dvd_mul_iff_left hG] at hg
    exact hg
  have hcmod : c ≡ 1 [MOD p ^ (b + 1)] := by
    apply modEq_one_of_prime_divisors hcpos
    intro q hq hqc
    let : Fact q.Prime := ⟨hq⟩
    have hqn : q ∣ n := dvd_trans hqc ⟨G, by simpa only [mul_comm] using hc⟩
    have hqS : q ∣ S := dvd_trans hqc hcs
    have hpow := pow_two_eq_one_of_dvd (dvd_trans hqn h)
    let d := orderOf (2 : ZMod q)
    have hd : d ∣ r * p ^ a := orderOf_dvd_of_pow_eq_one hpow
    have hdu : ¬d ∣ u := by
      intro hdU
      have hpowU : (2 : ZMod q) ^ u = 1 := orderOf_dvd_iff_pow_eq_one.mp hdU
      have hqv : q ∣ v := by
        have hz := (ZMod.natCast_eq_zero_iff S q).mpr hqS
        apply (ZMod.natCast_eq_zero_iff v q).mp
        simpa [S, hpowU] using hz
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqn, hq.dvd_of_dvd_pow hqv⟩) hcp
    obtain ⟨x, y, hx, hy, hxy⟩ := dvd_mul.mp hd
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
    have hbi : b + 1 ≤ i := by
      by_contra hh
      exact hdu (hxy ▸ Nat.mul_dvd_mul hx (pow_dvd_pow _ (by omega)))
    have hne : (2 : ZMod q) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (mul_ne_zero hr (pow_ne_zero _ hp.ne_zero))] at hpow
      exact zero_ne_one hpow
    have hdq : d ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hne
    have hpd : p ^ (b + 1) ∣ d := by
      rw [hxy]
      exact dvd_trans (pow_dvd_pow _ hbi) (dvd_mul_left _ _)
    exact (Nat.modEq_of_dvd' hq.pos (dvd_trans hpd hdq)).symm
  change G ≡ n [MOD p ^ (b + 1)]
  rw [hc]
  simpa using (hcmod.mul_left G).symm

private theorem coprime_sub_one_of_dvd {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hpk : p ∣ k) : (k - 1).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hp'
  have hsum : p ∣ k - 1 + 1 := by rwa [Nat.sub_add_cancel hk]
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hp').mpr hsum)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem no_residue_for_four_times_three_pow (a : Fin 108) :
    ((4 * 3 ^ a.val - 1).gcd 2545165805) % 27 ≠ 26 := by
  revert a
  decide

private theorem no_four_times_three_pow (a : ℕ) :
    ¬ ((4 * 3 ^ a) ^ 4 - 1 ∣ 2 ^ (4 * 3 ^ a) - 1) := by
  intro h
  by_cases ha : 3 ≤ a
  · let k := 4 * 3 ^ a
    have hk : 1 < k := by
      have hpow := Nat.one_le_pow a 3 (by decide)
      dsimp [k]
      omega
    have h27 : 27 ∣ k := by
      have hp : (3 : ℕ) ^ 3 ∣ 3 ^ a := pow_dvd_pow _ ha
      exact hp.trans (dvd_mul_left _ _)
    have h3 : 3 ∣ k := dvd_trans (by decide : 3 ∣ 27) h27
    have hcop := coprime_sub_one_of_dvd hk.le Nat.prime_three h3
    have hdiv := sub_one_dvd_of_divisibility h
    have hg := gcd_mersenne_mod_prime_pow (n := k - 1) (r := 4) (a := a) (b := 2)
      (by omega) (by decide) Nat.prime_three (by omega) hcop hdiv
    -- The smaller Mersenne number is 2^36 - 1. Removing its factor 3^3 preserves the gcd.
    change (k - 1).gcd (27 * 2545165805) ≡ k - 1 [MOD 27] at hg
    have hcop27 : (k - 1).Coprime 27 := hcop.pow_right 3
    have hG : (k - 1).gcd (27 * 2545165805) = (k - 1).gcd 2545165805 := by
      apply Nat.dvd_antisymm
      · have hleft := Nat.gcd_dvd_left (k - 1) (27 * 2545165805)
        have hright := Nat.gcd_dvd_right (k - 1) (27 * 2545165805)
        exact Nat.dvd_gcd hleft ((hcop27.coprime_dvd_left hleft).dvd_mul_left.mp hright)
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))
    rw [hG] at hg
    have hR : (3 : ℕ) ^ a ≡ 3 ^ (a % 108) [MOD 2545165805] := by
      have hperiod : (3 : ℕ) ^ 108 ≡ 1 [MOD 2545165805] := by decide
      conv_lhs => rw [← Nat.div_add_mod a 108, pow_add, pow_mul]
      simpa using (hperiod.pow (a / 108)).mul_right (3 ^ (a % 108))
    have hR' : k - 1 ≡ 4 * 3 ^ (a % 108) - 1 [MOD 2545165805] := by
      have hpow := Nat.one_le_pow (a % 108) 3 (by decide)
      exact (hR.mul_left 4).sub hk.le (by omega) Nat.ModEq.rfl
    have hrem : k - 1 ≡ 26 [MOD 27] := by change (k - 1) % 27 = 26; omega
    rw [hR'.gcd_eq] at hg
    exact no_residue_for_four_times_three_pow ⟨a % 108, Nat.mod_lt _ (by decide)⟩
      (show _ % 27 = 26 from hg.trans hrem)
  · interval_cases a <;> norm_num at h

private theorem dvd_fifteen_add_one_dvd_forty_eight :
    ∀ d : Fin 16, d.val ∣ 15 → d.val + 1 ∣ 48 := by decide

theorem no_four_times_odd_prime_pow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0) :
    ¬ ((4 * p ^ a) ^ 4 - 1 ∣ 2 ^ (4 * p ^ a) - 1) := by
  intro h
  let k := 4 * p ^ a
  have hpk : p ∣ k := (dvd_pow_self p ha).trans (dvd_mul_left _ _)
  have hk : 1 < k := by
    have hpow := Nat.one_le_pow a p hp.pos
    dsimp [k]
    omega
  have hcop := coprime_sub_one_of_dvd hk.le hp hpk
  have hg := gcd_mersenne_mod_prime_pow (n := k - 1) (r := 4) (a := a) (b := 0)
    (by omega) (by decide) hp (by omega) hcop (sub_one_dvd_of_divisibility h)
  let d := (k - 1).gcd 15
  have hg' : d ≡ k - 1 [MOD p] := by simpa [d] using hg
  have h0 : k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
  have hd : p ∣ d + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((hg'.add_right 1).trans (by simpa only [Nat.sub_add_cancel hk.le] using h0))
  have hd15 : d ∣ 15 := Nat.gcd_dvd_right _ _
  have hdlt : d < 16 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd15)
  have hp48 := hd.trans (dvd_fifteen_add_one_dvd_forty_eight ⟨d, hdlt⟩ hd15)
  have hp3 : p = 3 := by
    change p ∣ 2 ^ 4 * 3 at hp48
    rcases hp.dvd_mul.mp hp48 with h2 | h3
    · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))).elim
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
  subst p
  exact no_four_times_three_pow a h

theorem conjecture_iff_no_odd_prime_divisor :
    (∀ k : ℕ, k ^ 4 - 1 ∣ 2 ^ k - 1 → 1 < k → ∃ n : ℕ, 2 ≤ n ∧ k = 2 ^ (2 ^ n)) ↔
      (∀ k p : ℕ, k ^ 4 - 1 ∣ 2 ^ k - 1 → 1 < k → p.Prime → p ∣ k → p = 2) := by
  constructor
  · intro hc k p h hk hp hpk
    obtain ⟨n, _, rfl⟩ := hc k h hk
    exact ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hpk)).resolve_left hp.ne_one
  · intro hodd k h hk
    let t := k.primeFactorsList.length
    have hkt : k = 2 ^ t := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : k ≠ 0)
      (fun {_} hp hd => hodd k _ h hk hp hd)
    rw [hkt] at h ⊢
    obtain ⟨n, hn, hn'⟩ := classification_of_power_two h
    exact ⟨n, hn, by rw [hn']⟩

/-- A prime power in the composite-modulus order occurs already at a prime
dividing the modulus when the modulus is coprime to an admissible exponent. -/
theorem prime_order_witness {n k p e : ℕ} (hk : 0 < k) (hc : n.Coprime k)
    (h : n ∣ 2 ^ k - 1) (hp : p.Prime) (he : 0 < e)
    (hpe : p ^ e ∣ orderOf (2 : ZMod n)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ p ^ e ∣ orderOf (2 : ZMod q) := by
  let d := orderOf (2 : ZMod n)
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd h)
  have hdpos := Nat.pos_of_dvd_of_pos hdk hk
  obtain ⟨s, hs⟩ : p ^ e ∣ d := hpe
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let u := s * p ^ f
  have hud : u * p = d := by rw [hs]; dsimp [u]; ring
  have hu : u < d := by
    have hupos : 0 < u := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hud; omega
    nlinarith [hp.two_le, hud, Nat.mul_le_mul_left u hp.two_le]
  have hnA : ¬ n ∣ 2 ^ u - 1 := by
    intro ha
    exact (not_le_of_gt hu) (Nat.le_of_dvd (by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hud; omega)
      (orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd ha)))
  have hnd : n ∣ 2 ^ d - 1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by decide))).mp
    apply (ZMod.natCast_eq_natCast_iff 1 (2 ^ d) n).mp
    simp [d]
  let S : ℕ := ∑ i ∈ Finset.range p, ((2 : ℕ) ^ u) ^ i
  have hprod : n ∣ S * (2 ^ u - 1) := by
    change n ∣ (∑ i ∈ Finset.range p, ((2 : ℕ) ^ u) ^ i) * (2 ^ u - 1)
    rwa [geom_sum_mul_of_one_le (Nat.one_le_pow u 2 (by decide)), ← pow_mul, hud]
  have hnS : ¬ n.Coprime S := fun hcop => hnA (hcop.dvd_mul_left.mp hprod)
  obtain ⟨q, hq, hqn, hqS⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnS
  let t := orderOf (2 : ZMod q)
  have htd : t ∣ d := orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd (hqn.trans hnd))
  have htu : ¬ t ∣ u := by
    intro ht
    have hz : (2 : ZMod q) ^ u = 1 := orderOf_dvd_iff_pow_eq_one.mp ht
    have hqp : q ∣ p := by
      apply (ZMod.natCast_eq_zero_iff p q).mp
      simpa [S, hz] using (ZMod.natCast_eq_zero_iff S q).mpr hqS
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, hqn, hqp.trans ((dvd_mul_left p u).trans (hud ▸ hdk))⟩ hc
  rw [hs, mul_comm] at htd
  obtain ⟨x, y, hx, hy, hxy⟩ := dvd_mul.mp htd
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  have hj' : j = f + 1 := by
    by_contra hn
    apply htu
    rw [hxy]
    exact Nat.mul_dvd_mul hx (pow_dvd_pow _ (by omega))
  exact ⟨q, hq, hqn, by change p ^ (f + 1) ∣ t; rw [hxy, hj']; exact dvd_mul_left _ _⟩

theorem prime_power_order_sub_one_bound {k p e : ℕ} (hk : 1 < k)
    (h : k ^ 4 - 1 ∣ 2 ^ k - 1) (hp : p.Prime)
    (hpe : p ^ e ∣ orderOf (2 : ZMod (k - 1))) : p ^ (2 * e) ≤ k := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp; omega
  have hc : (k - 1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨q, hq, hqn, hqpe⟩ := prime_order_witness (by omega : 0 < k) hc
    (sub_one_dvd_of_divisibility h) hp he hpe
  have hdq := orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd
    (hqn.trans (sub_one_dvd_of_divisibility h)))
  have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdq (by omega)) hqpe
  rw [mul_comm 2 e, pow_mul]
  exact (pow_le_pow_left' hle 2).trans (order_two_square_le hk hq hqn h)

private theorem cofactor_one_mod {m q r : ℕ} (hq : 1 ≡ q [MOD m])
    (hn : 1 ≡ q * r [MOD m]) : 1 ≡ r [MOD m] := by
  simpa using hn.trans (hq.symm.mul_right r)

theorem square_bound_of_proper_plus_factor {k q m : ℕ}
    (hq : 1 < q) (hlt : q < k + 1) (hd : q ∣ k + 1)
    (hmk : m ∣ k) (hmq : m ∣ q - 1) : (m + 1) ^ 2 ≤ k + 1 := by
  obtain ⟨r, hr⟩ := hd
  have hr1 : 1 < r := by
    by_contra! hh
    interval_cases r <;> simp_all
  have hqmod := Nat.modEq_of_dvd' hq.le hmq
  have hn : 1 ≡ q * r [MOD m] := by
    rw [← hr]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hmk).symm.add_right 1
  have hmr := (Nat.modEq_iff_dvd' hr1.le).mp (cofactor_one_mod hqmod hn)
  have h1 := Nat.le_of_dvd (by omega : 0 < q - 1) hmq
  have h2 := Nat.le_of_dvd (by omega : 0 < r - 1) hmr
  rw [pow_two, hr]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem cube_bound_of_proper_square_plus_factor {k q m : ℕ}
    (hq : 1 < q) (hlt : q < k ^ 2 + 1) (hd : q ∣ k ^ 2 + 1)
    (hmk : m ∣ k) (hmq : m ∣ q - 1) : m ^ 3 ≤ k ^ 2 := by
  obtain ⟨r, hr⟩ := hd
  have hr1 : 1 < r := by
    by_contra! hh
    interval_cases r <;> simp_all
  have hqmod := Nat.modEq_of_dvd' hq.le hmq
  have hn : 1 ≡ q * r [MOD m] := by
    rw [← hr]
    simpa using ((Nat.modEq_zero_iff_dvd.mpr hmk).pow 2).symm.add_right 1
  obtain ⟨a, ha⟩ := hmq
  obtain ⟨b, hb⟩ := (Nat.modEq_iff_dvd' hr1.le).mp (cofactor_one_mod hqmod hn)
  obtain ⟨c, hc⟩ := hmk
  have hqa : q = m * a + 1 := by omega
  have hrb : r = m * b + 1 := by omega
  have hm : 0 < m := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hqa; omega
  have ha' : 0 < a := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hqa; omega
  have hb' : 0 < b := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hrb; omega
  have hEq : m * c ^ 2 = m * (a * b) + (a + b) := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [hc, hqa, hrb] at hr
    nlinarith only [hr]
  have hab : m ∣ a + b := (Nat.dvd_add_iff_right (dvd_mul_right m (a*b))).mpr
    (hEq ▸ dvd_mul_right m (c ^ 2))
  have hmab := Nat.le_of_dvd (by omega : 0 < a+b) hab
  have hprod : a + b ≤ a*b + 1 := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha'.ne'
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb'.ne'
    nlinarith only [Nat.zero_le (a'*b')]
  have hlt' : a*b < c ^ 2 := by
    by_contra! hh
    have := Nat.mul_le_mul_left m hh
    omega
  have hbound : m ≤ c ^ 2 := by omega
  calc m ^ 3 = m ^ 2 * m := by ring
       _ ≤ m ^ 2 * c ^ 2 := Nat.mul_le_mul_left _ hbound
       _ = k ^ 2 := by rw [hc, mul_pow]

/-- The sixteen divisors of 2^16 - 1 settle all periods dividing 16. -/
theorem power_two_of_small_period {k : ℕ} (hk : 1 < k)
    (h : k ^ 4 - 1 ∣ 2 ^ k - 1) (hd : k - 1 ∣ 65535) : ∃ s : ℕ, k = 2 ^ s := by
  obtain ⟨a, b, ha, hb, hab⟩ := dvd_mul.mp (show k - 1 ∣ (3 * 5) * (17 * 257) from hd)
  obtain ⟨x, y, hx, hy, rfl⟩ := dvd_mul.mp ha
  obtain ⟨z, w, hz, hw, rfl⟩ := dvd_mul.mp hb
  have heq : k = x * y * (z * w) + 1 := by omega
  have hm := pow_two_eq_one_of_dvd h
  clear hab hd hk h
  subst k
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hx with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hy with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hz with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp hw with rfl | rfl
  all_goals
    first
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨4, rfl⟩
    | exact ⟨8, rfl⟩
    | exact ⟨16, rfl⟩
    | exfalso
      reduce_mod_char at hm <;> revert hm <;> decide

end HaslerPartial

#print axioms HaslerPartial.even_of_divisibility
#print axioms HaslerPartial.classification_of_power_two
#print axioms HaslerPartial.square_add_one_dvd_of_divisibility
#print axioms HaslerPartial.four_dvd_of_divisibility
#print axioms HaslerPartial.order_two_square_le
#print axioms HaslerPartial.le_mersenne_bound_of_large_prime
#print axioms HaslerPartial.gcd_mersenne_mod_prime_pow
#print axioms HaslerPartial.no_four_times_odd_prime_pow
#print axioms HaslerPartial.conjecture_iff_no_odd_prime_divisor
#print axioms HaslerPartial.prime_order_witness
#print axioms HaslerPartial.prime_power_order_sub_one_bound
#print axioms HaslerPartial.square_bound_of_proper_plus_factor
#print axioms HaslerPartial.cube_bound_of_proper_square_plus_factor
#print axioms HaslerPartial.power_two_of_small_period


-- Append this block to the existing HaslerPartial.lean (same file).
-- It is a draft: run Lean locally to check elaboration and kernel verification.
namespace HaslerPartial

/-- A necessary condition for any k = r * p^a, with a > 0. -/
theorem prime_dvd_gcd_mersenne_add_one {r p a : ℕ}
    (hr : 0 < r) (hp : p.Prime) (ha : 0 < a)
    (h : (r * p ^ a) ^ 4 - 1 ∣ 2 ^ (r * p ^ a) - 1) :
    p ∣ (r * p ^ a - 1).gcd (2 ^ r - 1) + 1 := by
  let k := r * p ^ a
  have hpk : p ∣ k := (dvd_pow_self p ha.ne').trans (dvd_mul_left _ _)
  have hk : 1 < k := by
    have hpow : p ≤ p ^ a := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p ha.ne')
    have := Nat.mul_le_mul (show 1 ≤ r by omega) hpow
    dsimp [k]
    simpa using (lt_of_lt_of_le hp.one_lt (show p ≤ r * p ^ a by simpa using this))
  have hc := coprime_sub_one_of_dvd hk.le hp hpk
  have hg := gcd_mersenne_mod_prime_pow (n := k - 1) (r := r) (a := a) (b := 0)
    (by omega) hr.ne' hp ha hc (sub_one_dvd_of_divisibility h)
  have hg' : (k - 1).gcd (2 ^ r - 1) ≡ k - 1 [MOD p] := by simpa using hg
  have h0 : k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
  exact Nat.modEq_zero_iff_dvd.mp ((hg'.add_right 1).trans
    (by simpa only [Nat.sub_add_cancel hk.le] using h0))

/-- A finite arithmetic certificate for the possible odd primes when r = 8. -/
private theorem dvd_255_add_one (d : Fin 256) :
    d.val ∣ 255 → d.val + 1 ∣ 2 ^ 8 * 3 ^ 2 * 13 * 43 := by
  revert d
  decide

/-- This reduces the entire 8*p^a family to three primes. -/
theorem eight_times_prime_pow_candidates {p a : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (ha : 0 < a)
    (h : (8 * p ^ a) ^ 4 - 1 ∣ 2 ^ (8 * p ^ a) - 1) :
    p = 3 ∨ p = 13 ∨ p = 43 := by
  let d := (8 * p ^ a - 1).gcd 255
  have hd : d ∣ 255 := Nat.gcd_dvd_right _ _
  have hdlt : d < 256 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
  have hpd : p ∣ d + 1 := by
    simpa [d] using prime_dvd_gcd_mersenne_add_one (r := 8) (by decide) hp ha h
  have hprod := hpd.trans (dvd_255_add_one ⟨d, hdlt⟩ hd)
  rcases hp.dvd_mul.mp hprod with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))).elim
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp h))

-- Period certificates: use gcd congruence and the existing lifting lemma to
-- transfer these finite results back to the arbitrary exponent a.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem eight_thirteen_certificate (a : Fin 8) :
    ¬ (((8 * 13 ^ a.val - 1).gcd 255 % 13 = 12) ∧
       ((8 * 13 ^ a.val + 1).gcd 255 % 13 = 1)) := by
  revert a
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem eight_fortythree_certificate (a : Fin 8) :
    ¬ (((8 * 43 ^ a.val - 1).gcd 255 % 43 = 42) ∧
       ((8 * 43 ^ a.val + 1).gcd 255 % 43 = 1)) := by
  revert a
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem eight_three_certificate (a : Fin 240) :
    ¬ (((8 * 3 ^ a.val - 1).gcd 85 % 3 = 2) ∧
       (((8 * 3 ^ a.val) ^ 2 + 1).gcd 85 % 3 = 1) ∧
       ((8 * 3 ^ a.val - 1).gcd 1864135 % 9 = 8)) := by
  revert a
  decide

theorem eight_period13 : (13 : ℕ)^8 ≡ 1 [MOD 255] := by decide
theorem eight_period43 : (43 : ℕ)^8 ≡ 1 [MOD 255] := by decide
theorem eight_period3a : (3 : ℕ)^240 ≡ 1 [MOD 85] := by decide
theorem eight_period3b : (3 : ℕ)^240 ≡ 1 [MOD 1864135] := by decide

end HaslerPartial

#print axioms HaslerPartial.prime_dvd_gcd_mersenne_add_one
#print axioms HaslerPartial.eight_times_prime_pow_candidates
#print axioms HaslerPartial.eight_three_certificate
-- Append after the verified HaslerNext.lean. This extension is not yet compiled.
namespace HaslerPartial

private theorem eight_add_one_dvd {k : ℕ} (hk : 0 < k)
    (h : k^4 - 1 ∣ 2^k - 1) : k+1 ∣ 2^k-1 := by
  apply dvd_trans _ h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨j * ((j+1)^2+1), ?_⟩
  change (j+1)^4 - 1 = (j+1+1)*(j*((j+1)^2+1))
  have he : (j+1)^4 = (j+1+1)*(j*((j+1)^2+1))+1 := by ring
  omega

private theorem eight_coprime_plus {k p : ℕ} (hp : p.Prime) (hpk : p ∣ k) :
    (k+1).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpk).mpr hd)

private theorem eight_strip {n p m : ℕ} (hc : n.Coprime p) :
    n.gcd (p*m) = n.gcd m := by
  apply Nat.dvd_antisymm
  · have hl := Nat.gcd_dvd_left n (p*m)
    have hr := Nat.gcd_dvd_right n (p*m)
    exact Nat.dvd_gcd hl ((hc.coprime_dvd_left hl).dvd_mul_left.mp hr)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))

private theorem eight_period_reduce {p a t M : ℕ} (h : p^t ≡ 1 [MOD M]) :
    p^a ≡ p^(a%t) [MOD M] := by
  conv_lhs => rw [← Nat.div_add_mod a t, pow_add, pow_mul]
  simpa using (h.pow (a/t)).mul_right (p^(a%t))

private theorem eight_period_minus {p a t M : ℕ} (hp : 0 < p)
    (h : p^t ≡ 1 [MOD M]) :
    (8*p^a-1).gcd M = (8*p^(a%t)-1).gcd M := by
  have h1 := Nat.one_le_pow a p hp
  have h2 := Nat.one_le_pow (a%t) p hp
  have hh : 8*p^a-1 ≡ 8*p^(a%t)-1 [MOD M] :=
    ((eight_period_reduce (a := a) h).mul_left 8).sub (by omega) (by omega) Nat.ModEq.rfl
  exact hh.gcd_eq

private theorem eight_period_plus {p a t M : ℕ} (h : p^t ≡ 1 [MOD M]) :
    (8*p^a+1).gcd M = (8*p^(a%t)+1).gcd M := by
  exact (((eight_period_reduce (a := a) h).mul_left 8).add_right 1).gcd_eq

private theorem eight_period_square {p a t M : ℕ} (h : p^t ≡ 1 [MOD M]) :
    ((8*p^a)^2+1).gcd M = ((8*p^(a%t))^2+1).gcd M := by
  exact ((((eight_period_reduce (a := a) h).mul_left 8).pow 2).add_right 1).gcd_eq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem eight_exclude_13_43 {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hpc : p = 13 ∨ p = 43)
    (h : (8*p^a)^4-1 ∣ 2^(8*p^a)-1) : False := by
  let k := 8*p^a
  have h1 := Nat.one_le_pow a p hp.pos
  have hk : 1 < k := by dsimp [k]; omega
  have hpk : p ∣ k := (dvd_pow_self p ha.ne').trans (dvd_mul_left _ _)
  have hminus := gcd_mersenne_mod_prime_pow (n := k-1) (r := 8) (a := a) (b := 0)
    (by omega) (by decide) hp ha (coprime_sub_one_of_dvd hk.le hp hpk) (sub_one_dvd_of_divisibility h)
  have hplus := gcd_mersenne_mod_prime_pow (n := k+1) (r := 8) (a := a) (b := 0)
    (by omega) (by decide) hp ha (eight_coprime_plus hp hpk) (eight_add_one_dvd (by omega) h)
  simp only [pow_zero, mul_one, zero_add, pow_one] at hminus hplus
  have hm : (k-1).gcd 255 ≡ p-1 [MOD p] := by
    have hz : k ≡ p [MOD p] := (Nat.modEq_zero_iff_dvd.mpr hpk).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm
    exact (show (k-1).gcd 255 ≡ k-1 [MOD p] from hminus).trans
      (hz.sub (by omega) hp.one_lt.le Nat.ModEq.rfl)
  have hp' : (k+1).gcd 255 ≡ 1 [MOD p] := by
    have hz : k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
    exact (show (k+1).gcd 255 ≡ k+1 [MOD p] from hplus).trans (hz.add_right 1)
  rcases hpc with rfl | rfl
  · dsimp [k] at hm hp'
    rw [eight_period_minus (a := a) (by decide : 0 < 13) eight_period13] at hm
    rw [eight_period_plus (a := a) eight_period13] at hp'
    exact eight_thirteen_certificate ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨hm, hp'⟩
  · dsimp [k] at hm hp'
    rw [eight_period_minus (a := a) (by decide : 0 < 43) eight_period43] at hm
    rw [eight_period_plus (a := a) eight_period43] at hp'
    exact eight_fortythree_certificate ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨hm, hp'⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem eight_exclude_three {a : ℕ} (ha : 0 < a)
    (h : (8*3^a)^4-1 ∣ 2^(8*3^a)-1) : False := by
  by_cases ha2 : 2 ≤ a
  · let k := 8*3^a
    have h1 := Nat.one_le_pow a 3 (by decide)
    have hk : 1 < k := by dsimp [k]; omega
    have h3 : 3 ∣ k := (dvd_pow_self 3 ha.ne').trans (dvd_mul_left _ _)
    have h9 : 9 ∣ k := (show (3:ℕ)^2 ∣ 3^a from pow_dvd_pow _ ha2).trans (dvd_mul_left _ _)
    have hc := coprime_sub_one_of_dvd hk.le Nat.prime_three h3
    have hcs := eight_coprime_plus Nat.prime_three (dvd_trans h3 (dvd_pow_self k (by decide : 2 ≠ 0)))
    have hm := gcd_mersenne_mod_prime_pow (n := k-1) (r := 8) (a := a) (b := 0)
      (by omega) (by decide) Nat.prime_three ha hc (sub_one_dvd_of_divisibility h)
    have hs := gcd_mersenne_mod_prime_pow (n := k^2+1) (r := 8) (a := a) (b := 0)
      (by positivity) (by decide) Nat.prime_three ha hcs (square_add_one_dvd_of_divisibility h)
    have hn := gcd_mersenne_mod_prime_pow (n := k-1) (r := 8) (a := a) (b := 1)
      (by omega) (by decide) Nat.prime_three (by omega) hc (sub_one_dvd_of_divisibility h)
    change (k-1).gcd (3*85) ≡ k-1 [MOD 3] at hm
    change (k^2+1).gcd (3*85) ≡ k^2+1 [MOD 3] at hs
    change (k-1).gcd (9*1864135) ≡ k-1 [MOD 9] at hn
    rw [eight_strip hc] at hm
    rw [eight_strip hcs] at hs
    rw [eight_strip (show (k-1).Coprime 9 from hc.pow_right 2)] at hn
    have hm' : (k-1).gcd 85 % 3 = 2 := by
      have hz : k ≡ 3 [MOD 3] := (Nat.modEq_zero_iff_dvd.mpr h3).trans (by decide)
      exact hm.trans (hz.sub (by omega) (by decide) Nat.ModEq.rfl)
    have hs' : (k^2+1).gcd 85 % 3 = 1 := by
      have hz : k ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr h3
      have hz1 : k^2+1 ≡ 1 [MOD 3] := (hz.pow 2).add_right 1
      exact hs.trans hz1
    have hn' : (k-1).gcd 1864135 % 9 = 8 := by
      have hz : k ≡ 9 [MOD 9] := (Nat.modEq_zero_iff_dvd.mpr h9).trans (by decide)
      exact hn.trans (hz.sub (by omega) (by decide) Nat.ModEq.rfl)
    dsimp [k] at hm' hs' hn'
    rw [eight_period_minus (a := a) (by decide : 0 < 3) eight_period3a] at hm'
    rw [eight_period_square (a := a) eight_period3a] at hs'
    rw [eight_period_minus (a := a) (by decide : 0 < 3) eight_period3b] at hn'
    exact eight_three_certificate ⟨a%240, Nat.mod_lt _ (by decide)⟩ ⟨hm', hs', hn'⟩
  · have he : a = 1 := by omega
    subst a
    norm_num at h

/-- No solution of Hasler's divisibility condition is eight times a positive
power of an odd prime. -/
theorem no_eight_times_odd_prime_pow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) : ¬ ((8*p^a)^4-1 ∣ 2^(8*p^a)-1) := by
  intro h
  rcases eight_times_prime_pow_candidates hp hp2 ha h with h3 | h13 | h43
  · subst p
    exact eight_exclude_three ha h
  · exact eight_exclude_13_43 hp ha (Or.inl h13) h
  · exact eight_exclude_13_43 hp ha (Or.inr h43) h

end HaslerPartial
#print axioms HaslerPartial.no_eight_times_odd_prime_pow

namespace HaslerPartial

private theorem six_residue_certificate (i : Fin 6) :
    (2 : ℕ)^i.val % 9 = 1 → i.val = 0 := by
  revert i
  decide

/-- Hasler's divisibility condition excludes every k with k-1 a prime power. -/
theorem no_prime_power_predecessor {q a : ℕ} (hq : q.Prime) (ha : 0 < a) :
    ¬ ((q^a+1)^4-1 ∣ 2^(q^a+1)-1) := by
  intro h
  let k := q^a+1
  have hk : 1 < k := by
    have hp := Nat.one_le_pow a q hq.pos
    dsimp [k]
    omega
  have hkm : k-1 = q^a := by simp [k]
  have hqd : q ∣ k-1 := by
    rw [hkm]
    exact dvd_pow_self q ha.ne'
  have hsub : k-1 ∣ 2^k-1 := sub_one_dvd_of_divisibility h
  have hqpow := pow_two_eq_one_of_dvd (hqd.trans hsub)
  let d := orderOf (2 : ZMod q)
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one hqpow
  let : Fact q.Prime := ⟨hq⟩
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hqpow
    exact zero_ne_one hqpow
  have hdq : d ∣ q-1 := ZMod.orderOf_dvd_card_sub_one hne
  have hmod : 1 ≡ q [MOD d] := Nat.modEq_of_dvd' hq.one_lt.le hdq
  have htwo : 2 ≡ k [MOD d] := by
    simpa [k] using (hmod.pow a).add_right 1
  have hd2 : d ∣ 2 := Nat.modEq_zero_iff_dvd.mp
    (htwo.trans (Nat.modEq_zero_iff_dvd.mpr hdk))
  have hz : (2 : ZMod q)^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
  have hq3 : q ∣ 3 := by
    apply (ZMod.natCast_eq_zero_iff 3 q).mp
    change (3 : ZMod q) = 0
    calc
      (3 : ZMod q) = (2 : ZMod q)^2 - 1 := by ring
      _ = 0 := by rw [hz, sub_self]
  have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
  subst q
  by_cases ha2 : 2 ≤ a
  · have h9 : 9 ∣ k-1 := by
      rw [hkm]
      exact pow_dvd_pow 3 ha2
    have hm : 1 ≡ 2^k [MOD 9] :=
      Nat.modEq_of_dvd' (Nat.one_le_pow k 2 (by decide)) (h9.trans hsub)
    have hper : (2 : ℕ)^6 ≡ 1 [MOD 9] := by decide
    have hred : (2 : ℕ)^k ≡ 2^(k%6) [MOD 9] :=
      eight_period_reduce (a := k) hper
    have hr : (2 : ℕ)^(k%6) % 9 = 1 := hred.symm.trans hm.symm
    have hz6 : k%6 = 0 := six_residue_certificate ⟨k%6, Nat.mod_lt _ (by decide)⟩ hr
    have h3k : 3 ∣ k := (show 3 ∣ 6 by decide).trans (Nat.dvd_of_mod_eq_zero hz6)
    have hsum : 3 ∣ k-1+1 := by rwa [Nat.sub_add_cancel hk.le]
    have hOne : 3 ∣ 1 := (Nat.dvd_add_iff_right hqd).mpr hsum
    exact Nat.prime_three.not_dvd_one hOne
  · have ha1 : a = 1 := by omega
    subst a
    norm_num at h

end HaslerPartial

#print axioms HaslerPartial.no_prime_power_predecessor

namespace HaslerPartial

/-- A prime-power factor of k-1 divides the Mersenne number indexed by
one plus its complementary factor. -/
theorem predecessor_prime_power_cofactor {k r q a : ℕ} (hk : 1 < k)
    (hq : q.Prime) (ha : 0 < a) (hkr : k - 1 = r * q^a)
    (h : k^4-1 ∣ 2^k-1) : q^a ∣ 2^(r+1)-1 := by
  have hqa : q^a ∣ k-1 := by rw [hkr]; exact dvd_mul_left _ _
  have hqk : q ∣ k-1 := (dvd_pow_self q ha.ne').trans hqa
  have hqnc : ¬ q ∣ k := by
    intro hd
    have hs : q ∣ k-1+1 := by rwa [Nat.sub_add_cancel hk.le]
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqk).mpr hs)
  have hsub := sub_one_dvd_of_divisibility h
  have hp := pow_two_eq_one_of_dvd (hqk.trans hsub)
  let : Fact q.Prime := ⟨hq⟩
  let d := orderOf (2 : ZMod q)
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one hp
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hp
    exact zero_ne_one hp
  have hdq : d ∣ q-1 := ZMod.orderOf_dvd_card_sub_one hne
  have hqmod : 1 ≡ q [MOD d] := Nat.modEq_of_dvd' hq.one_lt.le hdq
  have hkm : k = r*q^a+1 := by omega
  have hmod : r+1 ≡ k [MOD d] := by
    rw [hkm]
    simpa using ((hqmod.pow a).mul_left r).add_right 1
  have hdr : d ∣ r+1 := Nat.modEq_zero_iff_dvd.mp
    (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hdk))
  obtain ⟨j, hj⟩ := hdk
  let S : ℕ := ∑ i ∈ Finset.range j, ((2 : ℕ)^d)^i
  have hfact : S * (2^d-1) = 2^k-1 := by
    rw [hj, pow_mul]
    exact geom_sum_mul_of_one_le (Nat.one_le_pow d 2 (by decide)) j
  have hqS : ¬ q ∣ S := by
    intro hdiv
    have hpow : (2 : ZMod q)^d = 1 := by simp [d]
    have hqj : q ∣ j := by
      apply (ZMod.natCast_eq_zero_iff j q).mp
      simpa [S, hpow] using (ZMod.natCast_eq_zero_iff S q).mpr hdiv
    apply hqnc
    rw [hj]
    exact hqj.trans (dvd_mul_left _ _)
  have hc : (q^a).Coprime S := (hq.coprime_iff_not_dvd.mpr hqS).pow_left a
  have hdiv := hqa.trans hsub
  rw [← hfact] at hdiv
  have hsmall : q^a ∣ 2^d-1 := hc.dvd_mul_left.mp hdiv
  obtain ⟨b, hb⟩ := hdr
  rw [hb, pow_mul]
  exact hsmall.trans (Nat.sub_one_dvd_pow_sub_one (2^d) b)

/-- The cofactor bound applies independently of the size of the prime. -/
theorem predecessor_cofactor_bound {k r q a : ℕ} (hk : 1 < k)
    (hq : q.Prime) (ha : 0 < a) (hkr : k-1 = r*q^a)
    (h : k^4-1 ∣ 2^k-1) : k ≤ r*(2^(r+1)-1)+1 := by
  have hd := predecessor_prime_power_cofactor hk hq ha hkr h
  have hpos : 0 < 2^(r+1)-1 := by
    have hh : 1 < (2 : ℕ)^(r+1) := one_lt_pow₀ (by decide) (by omega)
    omega
  have hle := Nat.le_of_dvd hpos hd
  have hm := Nat.mul_le_mul_left r hle
  omega

/-- The only admissible number whose predecessor is three times a positive
prime power is 16. -/
theorem predecessor_three_times_prime_power {k q a : ℕ} (hk : 1 < k)
    (hq : q.Prime) (ha : 0 < a) (hkr : k-1 = 3*q^a)
    (h : k^4-1 ∣ 2^k-1) : k = 16 := by
  have hd := predecessor_prime_power_cofactor hk hq ha hkr h
  change q^a ∣ 15 at hd
  have hle : q^a ≤ 15 := Nat.le_of_dvd (by decide) hd
  have hpos : 1 < q^a := one_lt_pow₀ hq.one_lt ha.ne'
  have h4 := four_dvd_of_divisibility hk h
  generalize hqa : q^a = n at hd hle hpos hkr
  interval_cases n <;> norm_num at hd <;> omega

end HaslerPartial

#print axioms HaslerPartial.predecessor_prime_power_cofactor
#print axioms HaslerPartial.predecessor_cofactor_bound
#print axioms HaslerPartial.predecessor_three_times_prime_power

namespace HaslerPartial

/-- For any positive j, a prime-power factor of k^j+1 that divides an
admissible Mersenne number also divides the Mersenne number with index r-1,
where r is its complementary factor. The r=1 case is tautological. -/
theorem plus_prime_power_cofactor {k j r q a : ℕ} (hk : 1 < k)
    (hj : 0 < j) (hq : q.Prime) (ha : 0 < a)
    (hkr : k^j+1 = r*q^a) (h : k^j+1 ∣ 2^k-1) :
    q^a ∣ 2^(r-1)-1 := by
  have hqa : q^a ∣ k^j+1 := by rw [hkr]; exact dvd_mul_left _ _
  have hqk : q ∣ k^j+1 := (dvd_pow_self q ha.ne').trans hqa
  have hqnc : ¬ q ∣ k := by
    intro hd
    have hdj : q ∣ k^j := hd.trans (dvd_pow_self k hj.ne')
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hdj).mpr hqk)
  have hp := pow_two_eq_one_of_dvd (hqk.trans h)
  let : Fact q.Prime := ⟨hq⟩
  let d := orderOf (2 : ZMod q)
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one hp
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hp
    exact zero_ne_one hp
  have hdq : d ∣ q-1 := ZMod.orderOf_dvd_card_sub_one hne
  have hqmod : 1 ≡ q [MOD d] := Nat.modEq_of_dvd' hq.one_lt.le hdq
  have hkmod : 0 ≡ k [MOD d] := (Nat.modEq_zero_iff_dvd.mpr hdk).symm
  have hn : 1 ≡ q^a*r [MOD d] := by
    rw [mul_comm, ← hkr]
    simpa only [zero_pow hj.ne', zero_add] using (hkmod.pow j).add_right 1
  have hqmoda : 1 ≡ q^a [MOD d] := by simpa using hqmod.pow a
  have hrmod : 1 ≡ r [MOD d] := cofactor_one_mod hqmoda hn
  have hrpos : 1 ≤ r := by
    by_contra! hh
    have hz : r = 0 := by omega
    simp [hz] at hkr
  have hdr : d ∣ r-1 := (Nat.modEq_iff_dvd' hrpos).mp hrmod
  obtain ⟨s, hs⟩ := hdk
  let S : ℕ := ∑ i ∈ Finset.range s, ((2 : ℕ)^d)^i
  have hfact : S * (2^d-1) = 2^k-1 := by
    rw [hs, pow_mul]
    exact geom_sum_mul_of_one_le (Nat.one_le_pow d 2 (by decide)) s
  have hqS : ¬ q ∣ S := by
    intro hd
    have hp' : (2 : ZMod q)^d = 1 := by simp [d]
    have hqs : q ∣ s := by
      apply (ZMod.natCast_eq_zero_iff s q).mp
      simpa [S, hp'] using (ZMod.natCast_eq_zero_iff S q).mpr hd
    apply hqnc
    rw [hs]
    exact hqs.trans (dvd_mul_left _ _)
  have hc : (q^a).Coprime S := (hq.coprime_iff_not_dvd.mpr hqS).pow_left a
  have hdiv := hqa.trans h
  rw [← hfact] at hdiv
  have hsmall : q^a ∣ 2^d-1 := hc.dvd_mul_left.mp hdiv
  obtain ⟨b, hb⟩ := hdr
  rw [hb, pow_mul]
  exact hsmall.trans (Nat.sub_one_dvd_pow_sub_one (2^d) b)

/-- If r>1, the cofactor gives an absolute upper bound on k^j+1. -/
theorem plus_cofactor_bound {k j r q a : ℕ} (hk : 1 < k)
    (hj : 0 < j) (hr : 1 < r) (hq : q.Prime) (ha : 0 < a)
    (hkr : k^j+1 = r*q^a) (h : k^j+1 ∣ 2^k-1) :
    k^j+1 ≤ r*(2^(r-1)-1) := by
  have hd := plus_prime_power_cofactor hk hj hq ha hkr h
  have hpos : 0 < 2^(r-1)-1 := by
    have hh : 1 < (2 : ℕ)^(r-1) := one_lt_pow₀ (by decide) (by omega)
    omega
  rw [hkr]
  exact Nat.mul_le_mul_left r (Nat.le_of_dvd hpos hd)

/-- Specialization to the factor k+1 in Hasler's condition. -/
theorem successor_prime_power_cofactor {k r q a : ℕ} (hk : 1 < k)
    (hq : q.Prime) (ha : 0 < a) (hkr : k+1 = r*q^a)
    (h : k^4-1 ∣ 2^k-1) : q^a ∣ 2^(r-1)-1 := by
  apply plus_prime_power_cofactor (j := 1) hk (by decide) hq ha
  · simpa using hkr
  · simpa using eight_add_one_dvd (by omega : 0 < k) h

/-- Specialization to the factor k^2+1 in Hasler's condition. -/
theorem square_successor_prime_power_cofactor {k r q a : ℕ} (hk : 1 < k)
    (hq : q.Prime) (ha : 0 < a) (hkr : k^2+1 = r*q^a)
    (h : k^4-1 ∣ 2^k-1) : q^a ∣ 2^(r-1)-1 :=
  plus_prime_power_cofactor hk (by decide : 0 < (2 : ℕ)) hq ha hkr
    (square_add_one_dvd_of_divisibility h)

end HaslerPartial

#print axioms HaslerPartial.plus_prime_power_cofactor
#print axioms HaslerPartial.plus_cofactor_bound
#print axioms HaslerPartial.successor_prime_power_cofactor
#print axioms HaslerPartial.square_successor_prime_power_cofactor

namespace HaslerPartial

/-- If a prime power divides a Mersenne number and its prime does not divide
 the exponent, the entire prime power already divides the Mersenne number
 indexed by the order modulo the prime. -/
theorem prime_power_dvd_mersenne_order {k q a : ℕ} (hk : 0 < k)
    (hq : q.Prime) (ha : 0 < a) (hqn : ¬ q ∣ k)
    (h : q^a ∣ 2^k-1) : q^a ∣ 2^(orderOf (2 : ZMod q))-1 := by
  have hqM : q ∣ 2^k-1 := (dvd_pow_self q ha.ne').trans h
  have hp := pow_two_eq_one_of_dvd hqM
  let d := orderOf (2 : ZMod q)
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one hp
  obtain ⟨s, hs⟩ := hdk
  let S : ℕ := ∑ i ∈ Finset.range s, ((2 : ℕ)^d)^i
  have hfact : S * (2^d-1) = 2^k-1 := by
    rw [hs, pow_mul]
    exact geom_sum_mul_of_one_le (Nat.one_le_pow d 2 (by decide)) s
  have hqS : ¬ q ∣ S := by
    intro hd
    have hp' : (2 : ZMod q)^d = 1 := by simp [d]
    have hqs : q ∣ s := by
      apply (ZMod.natCast_eq_zero_iff s q).mp
      simpa [S, hp'] using (ZMod.natCast_eq_zero_iff S q).mpr hd
    apply hqn
    rw [hs]
    exact hqs.trans (dvd_mul_left _ _)
  have hc : (q^a).Coprime S := (hq.coprime_iff_not_dvd.mpr hqS).pow_left a
  rw [← hfact] at h
  exact hc.dvd_mul_left.mp h

/-- Strong exponent reduction for every prime power dividing k^4-1. -/
theorem hasler_prime_power_gcd_exponent {k q a : ℕ} (hk : 1 < k)
    (hq : q.Prime) (ha : 0 < a) (hqa : q^a ∣ k^4-1)
    (h : k^4-1 ∣ 2^k-1) : q^a ∣ 2^(k.gcd (q-1))-1 := by
  have hqN : q ∣ k^4-1 := (dvd_pow_self q ha.ne').trans hqa
  have hqnc : ¬ q ∣ k := by
    intro hd
    have hqp : q ∣ k^4 := hd.trans (dvd_pow_self k (by decide : 4 ≠ 0))
    have hsum : q ∣ k^4-1+1 := by
      rw [Nat.sub_add_cancel (Nat.one_le_pow 4 k (by omega))]
      exact hqp
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqN).mpr hsum)
  have hM := hqa.trans h
  have hsmall := prime_power_dvd_mersenne_order (by omega : 0 < k) hq ha hqnc hM
  let : Fact q.Prime := ⟨hq⟩
  have hp := pow_two_eq_one_of_dvd (hqN.trans h)
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hp
    exact zero_ne_one hp
  let d := orderOf (2 : ZMod q)
  have hd : d ∣ k.gcd (q-1) := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp)
    (ZMod.orderOf_dvd_card_sub_one hne)
  obtain ⟨s, hs⟩ := hd
  rw [hs, pow_mul]
  exact hsmall.trans (Nat.sub_one_dvd_pow_sub_one (2^d) s)

/-- In particular, the prime power divides the Fermat Mersenne number. -/
theorem hasler_prime_power_fermat {k q a : ℕ} (hk : 1 < k)
    (hq : q.Prime) (ha : 0 < a) (hqa : q^a ∣ k^4-1)
    (h : k^4-1 ∣ 2^k-1) : q^a ∣ 2^(q-1)-1 := by
  have hs := hasler_prime_power_gcd_exponent hk hq ha hqa h
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right k (q-1)
  rw [ht, pow_mul]
  exact hs.trans (Nat.sub_one_dvd_pow_sub_one (2^(k.gcd (q-1))) t)

/-- A repeated prime factor of k^4-1 must be a base-2 Wieferich prime. -/
theorem hasler_no_nonwieferich_square {k q : ℕ} (hk : 1 < k)
    (hq : q.Prime) (hqw : ¬ q^2 ∣ 2^(q-1)-1)
    (h : k^4-1 ∣ 2^k-1) : ¬ q^2 ∣ k^4-1 := by
  intro hqN
  exact hqw (hasler_prime_power_fermat hk hq (by decide : 0 < (2 : ℕ)) hqN h)

/-- Concrete forbidden square divisors, valid without any bound on k. -/
theorem hasler_small_square_exclusions {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) :
    (¬ 9 ∣ k^4-1) ∧ (¬ 25 ∣ k^4-1) ∧ (¬ 49 ∣ k^4-1) ∧
    (¬ 169 ∣ k^4-1) ∧ (¬ 289 ∣ k^4-1) := by
  exact ⟨hasler_no_nonwieferich_square hk Nat.prime_three (by decide) h,
    hasler_no_nonwieferich_square hk (by decide : Nat.Prime 5) (by decide) h,
    hasler_no_nonwieferich_square hk (by decide : Nat.Prime 7) (by decide) h,
    hasler_no_nonwieferich_square hk (by decide : Nat.Prime 13) (by decide) h,
    hasler_no_nonwieferich_square hk (by decide : Nat.Prime 17) (by decide) h⟩

end HaslerPartial

#print axioms HaslerPartial.prime_power_dvd_mersenne_order
#print axioms HaslerPartial.hasler_prime_power_gcd_exponent
#print axioms HaslerPartial.hasler_prime_power_fermat
#print axioms HaslerPartial.hasler_no_nonwieferich_square
#print axioms HaslerPartial.hasler_small_square_exclusions

namespace HaslerPartial

/-- For a fixed odd part m, a finite test of Mersenne gcds suffices to
exclude all exponents b >= s+1. The statement does not require m odd. -/
theorem fixed_part_period_exclusion {m s b : ℕ} (hm : 0 < m) (hb : s < b)
    (cert : ∀ i : Fin (m * 2^s),
      ¬ (((m*2^i.val-1).gcd (2^(m*2^s)-1) ≡ 2^(s+1)-1 [MOD 2^(s+1)]) ∧
         ((m*2^i.val+1).gcd (2^(m*2^s)-1) ≡ 1 [MOD 2^(s+1)]) ∧
         (((m*2^i.val)^2+1).gcd (2^(m*2^s)-1) ≡ 1 [MOD 2^(s+1)]))) :
    ¬ ((m*2^b)^4-1 ∣ 2^(m*2^b)-1) := by
  intro h
  let k := m*2^b
  let E := m*2^s
  let M := 2^E-1
  let P := 2^(s+1)
  have hkpos : 0 < k := by dsimp [k]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hPk : P ∣ k := (pow_dvd_pow 2 (by omega : s+1 ≤ b)).trans (dvd_mul_left _ _)
  have h2P : 2 ∣ P := by
    dsimp [P]
    exact dvd_pow_self 2 (by omega)
  have h2k : 2 ∣ k := h2P.trans hPk
  have hk : 1 < k := by have := Nat.le_of_dvd hkpos h2k; omega
  have hc := coprime_sub_one_of_dvd hk.le Nat.prime_two h2k
  have hcplus := eight_coprime_plus Nat.prime_two h2k
  have hcsq := eight_coprime_plus Nat.prime_two
    (h2k.trans (dvd_pow_self k (by decide : 2 ≠ 0)))
  have hminus : (k-1).gcd M ≡ k-1 [MOD P] :=
    gcd_mersenne_mod_prime_pow (n := k-1) (r := m) (a := b) (b := s)
      (by omega) hm.ne' Nat.prime_two hb hc (sub_one_dvd_of_divisibility h)
  have hplus : (k+1).gcd M ≡ k+1 [MOD P] :=
    gcd_mersenne_mod_prime_pow (n := k+1) (r := m) (a := b) (b := s)
      (by omega) hm.ne' Nat.prime_two hb hcplus (eight_add_one_dvd hkpos h)
  have hsquare : (k^2+1).gcd M ≡ k^2+1 [MOD P] :=
    gcd_mersenne_mod_prime_pow (n := k^2+1) (r := m) (a := b) (b := s)
      (by positivity) hm.ne' Nat.prime_two hb hcsq (square_add_one_dvd_of_divisibility h)
  have hz : k ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr hPk
  have hzP : k ≡ P [MOD P] := hz.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl P)).symm
  have hm' : (k-1).gcd M ≡ P-1 [MOD P] := hminus.trans
    (hzP.sub hk.le (by omega : 1 ≤ P) Nat.ModEq.rfl)
  have hp' : (k+1).gcd M ≡ 1 [MOD P] := hplus.trans (hz.add_right 1)
  have hzsq : k^2+1 ≡ 1 [MOD P] := (hz.pow 2).add_right 1
  have hs' : (k^2+1).gcd M ≡ 1 [MOD P] := hsquare.trans hzsq
  have hper : (2:ℕ)^E ≡ 1 [MOD M] :=
    (Nat.modEq_of_dvd' (Nat.one_le_pow E 2 (by decide)) (dvd_refl M)).symm
  have hred : k ≡ m*2^(b%E) [MOD M] :=
    (eight_period_reduce (a := b) hper).mul_left m
  have hredpos' : 0 < m*2^(b%E) := by positivity
  have hredpos : 1 ≤ m*2^(b%E) := by omega
  have hgm : (k-1).gcd M = (m*2^(b%E)-1).gcd M :=
    (hred.sub hk.le hredpos Nat.ModEq.rfl).gcd_eq
  have hgp : (k+1).gcd M = (m*2^(b%E)+1).gcd M := (hred.add_right 1).gcd_eq
  have hgs : (k^2+1).gcd M = ((m*2^(b%E))^2+1).gcd M :=
    ((hred.pow 2).add_right 1).gcd_eq
  rw [hgm] at hm'
  rw [hgp] at hp'
  rw [hgs] at hs'
  exact cert ⟨b%E, Nat.mod_lt _ hE⟩ ⟨hm', hp', hs'⟩

/-- Combine the periodic test with the finitely many smaller exponents. -/
theorem fixed_part_exclusion {m s b : ℕ} (hm : 0 < m)
    (cert : ∀ i : Fin (m * 2^s),
      ¬ (((m*2^i.val-1).gcd (2^(m*2^s)-1) ≡ 2^(s+1)-1 [MOD 2^(s+1)]) ∧
         ((m*2^i.val+1).gcd (2^(m*2^s)-1) ≡ 1 [MOD 2^(s+1)]) ∧
         (((m*2^i.val)^2+1).gcd (2^(m*2^s)-1) ≡ 1 [MOD 2^(s+1)])))
    (small : ∀ i : Fin (s+1), ¬ ((m*2^i.val)^4-1 ∣ 2^(m*2^i.val)-1)) :
    ¬ ((m*2^b)^4-1 ∣ 2^(m*2^b)-1) := by
  by_cases hb : s < b
  · exact fixed_part_period_exclusion hm hb cert
  · exact small ⟨b, by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_3 (b : ℕ) : ¬ ((3*2^b)^4-1 ∣ 2^(3*2^b)-1) := by
  apply fixed_part_exclusion (m := 3) (s := 1) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_5 (b : ℕ) : ¬ ((5*2^b)^4-1 ∣ 2^(5*2^b)-1) := by
  apply fixed_part_exclusion (m := 5) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_7 (b : ℕ) : ¬ ((7*2^b)^4-1 ∣ 2^(7*2^b)-1) := by
  apply fixed_part_exclusion (m := 7) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_9 (b : ℕ) : ¬ ((9*2^b)^4-1 ∣ 2^(9*2^b)-1) := by
  apply fixed_part_exclusion (m := 9) (s := 3) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_11 (b : ℕ) : ¬ ((11*2^b)^4-1 ∣ 2^(11*2^b)-1) := by
  apply fixed_part_exclusion (m := 11) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_13 (b : ℕ) : ¬ ((13*2^b)^4-1 ∣ 2^(13*2^b)-1) := by
  apply fixed_part_exclusion (m := 13) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_15 (b : ℕ) : ¬ ((15*2^b)^4-1 ∣ 2^(15*2^b)-1) := by
  apply fixed_part_exclusion (m := 15) (s := 3) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_17 (b : ℕ) : ¬ ((17*2^b)^4-1 ∣ 2^(17*2^b)-1) := by
  apply fixed_part_exclusion (m := 17) (s := 4) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_19 (b : ℕ) : ¬ ((19*2^b)^4-1 ∣ 2^(19*2^b)-1) := by
  apply fixed_part_exclusion (m := 19) (s := 4) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_21 (b : ℕ) : ¬ ((21*2^b)^4-1 ∣ 2^(21*2^b)-1) := by
  apply fixed_part_exclusion (m := 21) (s := 3) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_23 (b : ℕ) : ¬ ((23*2^b)^4-1 ∣ 2^(23*2^b)-1) := by
  apply fixed_part_exclusion (m := 23) (s := 4) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_25 (b : ℕ) : ¬ ((25*2^b)^4-1 ∣ 2^(25*2^b)-1) := by
  apply fixed_part_exclusion (m := 25) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_27 (b : ℕ) : ¬ ((27*2^b)^4-1 ∣ 2^(27*2^b)-1) := by
  apply fixed_part_exclusion (m := 27) (s := 1) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_29 (b : ℕ) : ¬ ((29*2^b)^4-1 ∣ 2^(29*2^b)-1) := by
  apply fixed_part_exclusion (m := 29) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_31 (b : ℕ) : ¬ ((31*2^b)^4-1 ∣ 2^(31*2^b)-1) := by
  apply fixed_part_exclusion (m := 31) (s := 4) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_33 (b : ℕ) : ¬ ((33*2^b)^4-1 ∣ 2^(33*2^b)-1) := by
  apply fixed_part_exclusion (m := 33) (s := 2) (b := b) (by decide)
  · decide
  · decide

/-- Any admissible k whose odd part is at most 33 has odd part one. -/
theorem small_odd_part_classification {m b : ℕ} (hm : m % 2 = 1)
    (h : (m*2^b)^4-1 ∣ 2^(m*2^b)-1) : m = 1 ∨ 33 < m := by
  by_cases hl : 33 < m
  · exact Or.inr hl
  left
  have hle : m ≤ 33 := by omega
  interval_cases m <;> norm_num at hm
  all_goals
    first
    | rfl
    | exact (no_odd_part_3 b h).elim
    | exact (no_odd_part_5 b h).elim
    | exact (no_odd_part_7 b h).elim
    | exact (no_odd_part_9 b h).elim
    | exact (no_odd_part_11 b h).elim
    | exact (no_odd_part_13 b h).elim
    | exact (no_odd_part_15 b h).elim
    | exact (no_odd_part_17 b h).elim
    | exact (no_odd_part_19 b h).elim
    | exact (no_odd_part_21 b h).elim
    | exact (no_odd_part_23 b h).elim
    | exact (no_odd_part_25 b h).elim
    | exact (no_odd_part_27 b h).elim
    | exact (no_odd_part_29 b h).elim
    | exact (no_odd_part_31 b h).elim
    | exact (no_odd_part_33 b h).elim

end HaslerPartial

#print axioms HaslerPartial.fixed_part_period_exclusion
#print axioms HaslerPartial.fixed_part_exclusion
#print axioms HaslerPartial.no_odd_part_3
#print axioms HaslerPartial.no_odd_part_5
#print axioms HaslerPartial.no_odd_part_7
#print axioms HaslerPartial.no_odd_part_9
#print axioms HaslerPartial.no_odd_part_11
#print axioms HaslerPartial.no_odd_part_13
#print axioms HaslerPartial.no_odd_part_15
#print axioms HaslerPartial.no_odd_part_17
#print axioms HaslerPartial.no_odd_part_19
#print axioms HaslerPartial.no_odd_part_21
#print axioms HaslerPartial.no_odd_part_23
#print axioms HaslerPartial.no_odd_part_25
#print axioms HaslerPartial.no_odd_part_27
#print axioms HaslerPartial.no_odd_part_29
#print axioms HaslerPartial.no_odd_part_31
#print axioms HaslerPartial.no_odd_part_33
#print axioms HaslerPartial.small_odd_part_classification


namespace HaslerPartial

/-- If p^(b+1) is too large to occur in the order modulo k-1,
all factors p beyond the b-th can be removed from the Mersenne exponent.
No coprimality assumption on r is needed. -/
theorem predecessor_reduced_prime_power_exponent {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hkr : k = r * p^a)
    (hlarge : k < p^(2*(b+1)))
    (h : k^4-1 ∣ 2^k-1) : k-1 ∣ 2^(r*p^b)-1 := by
  let d := orderOf (2 : ZMod (k-1))
  have hd : d ∣ k := orderOf_dvd_of_pow_eq_one
    (pow_two_eq_one_of_dvd (sub_one_dvd_of_divisibility h))
  have hn : ¬ p^(b+1) ∣ d := by
    intro hpd
    exact (not_le_of_gt hlarge) (prime_power_order_sub_one_bound hk h hp hpd)
  rw [hkr] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  have hib : i ≤ b := by
    by_contra hh
    apply hn
    rw [hxy]
    exact (pow_dvd_pow p (by omega : b+1 ≤ i)).trans (dvd_mul_left _ _)
  have hds : d ∣ r*p^b := by
    rw [hxy]
    exact Nat.mul_dvd_mul hx (pow_dvd_pow p hib)
  have hz : (2 : ZMod (k-1))^(r*p^b) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hds
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow (r*p^b) 2 (by decide))).mp
  apply (ZMod.natCast_eq_natCast_iff 1 (2^(r*p^b)) (k-1)).mp
  simpa using hz.symm

/-- An explicit numerical consequence of the reduction, valid for arbitrary
prime-power factors in the admissible exponent k. -/
theorem predecessor_prime_power_exponent_bound {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hkr : k = r*p^a)
    (hlarge : k < p^(2*(b+1)))
    (h : k^4-1 ∣ 2^k-1) : k ≤ 2^(r*p^b) := by
  have hdiv := predecessor_reduced_prime_power_exponent hk hp hkr hlarge h
  have hr : r ≠ 0 := by
    intro hz
    simp [hz] at hkr
    omega
  have hexp : r*p^b ≠ 0 := mul_ne_zero hr (pow_ne_zero _ hp.ne_zero)
  have hpow : 1 < (2 : ℕ)^(r*p^b) := one_lt_pow₀ (by decide) hexp
  have hle := Nat.le_of_dvd (by omega : 0 < 2^(r*p^b)-1) hdiv
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_35 (b : ℕ) : ¬ ((35*2^b)^4-1 ∣ 2^(35*2^b)-1) := by
  apply fixed_part_exclusion (m := 35) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_37 (b : ℕ) : ¬ ((37*2^b)^4-1 ∣ 2^(37*2^b)-1) := by
  apply fixed_part_exclusion (m := 37) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_39 (b : ℕ) : ¬ ((39*2^b)^4-1 ∣ 2^(39*2^b)-1) := by
  apply fixed_part_exclusion (m := 39) (s := 3) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_41 (b : ℕ) : ¬ ((41*2^b)^4-1 ∣ 2^(41*2^b)-1) := by
  apply fixed_part_exclusion (m := 41) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_43 (b : ℕ) : ¬ ((43*2^b)^4-1 ∣ 2^(43*2^b)-1) := by
  apply fixed_part_exclusion (m := 43) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_45 (b : ℕ) : ¬ ((45*2^b)^4-1 ∣ 2^(45*2^b)-1) := by
  apply fixed_part_exclusion (m := 45) (s := 3) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_47 (b : ℕ) : ¬ ((47*2^b)^4-1 ∣ 2^(47*2^b)-1) := by
  apply fixed_part_exclusion (m := 47) (s := 4) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_49 (b : ℕ) : ¬ ((49*2^b)^4-1 ∣ 2^(49*2^b)-1) := by
  apply fixed_part_exclusion (m := 49) (s := 4) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_51 (b : ℕ) : ¬ ((51*2^b)^4-1 ∣ 2^(51*2^b)-1) := by
  apply fixed_part_exclusion (m := 51) (s := 2) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_53 (b : ℕ) : ¬ ((53*2^b)^4-1 ∣ 2^(53*2^b)-1) := by
  apply fixed_part_exclusion (m := 53) (s := 4) (b := b) (by decide)
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_odd_part_55 (b : ℕ) : ¬ ((55*2^b)^4-1 ∣ 2^(55*2^b)-1) := by
  apply fixed_part_exclusion (m := 55) (s := 2) (b := b) (by decide)
  · decide
  · decide

/-- Every admissible k with odd part at most 55 is a power of two. -/
theorem odd_part_up_to_55 {m b : ℕ} (hm : m % 2 = 1)
    (h : (m*2^b)^4-1 ∣ 2^(m*2^b)-1) : m = 1 ∨ 55 < m := by
  rcases small_odd_part_classification hm h with h1 | h33
  · exact Or.inl h1
  by_cases h55 : 55 < m
  · exact Or.inr h55
  have hle : m ≤ 55 := by omega
  interval_cases m <;> norm_num at hm
  all_goals
    first
    | exact (no_odd_part_35 b h).elim
    | exact (no_odd_part_37 b h).elim
    | exact (no_odd_part_39 b h).elim
    | exact (no_odd_part_41 b h).elim
    | exact (no_odd_part_43 b h).elim
    | exact (no_odd_part_45 b h).elim
    | exact (no_odd_part_47 b h).elim
    | exact (no_odd_part_49 b h).elim
    | exact (no_odd_part_51 b h).elim
    | exact (no_odd_part_53 b h).elim
    | exact (no_odd_part_55 b h).elim

end HaslerPartial

#print axioms HaslerPartial.predecessor_reduced_prime_power_exponent
#print axioms HaslerPartial.predecessor_prime_power_exponent_bound
#print axioms HaslerPartial.no_odd_part_35
#print axioms HaslerPartial.no_odd_part_37
#print axioms HaslerPartial.no_odd_part_39
#print axioms HaslerPartial.no_odd_part_41
#print axioms HaslerPartial.no_odd_part_43
#print axioms HaslerPartial.no_odd_part_45
#print axioms HaslerPartial.no_odd_part_47
#print axioms HaslerPartial.no_odd_part_49
#print axioms HaslerPartial.no_odd_part_51
#print axioms HaslerPartial.no_odd_part_53
#print axioms HaslerPartial.no_odd_part_55
#print axioms HaslerPartial.odd_part_up_to_55

namespace HaslerPartial

private theorem composite_factorization {k : ℕ} (hk : 0 < k) :
    k^4-1 = (k-1)*(k+1)*(k^2+1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change (j+1)^4-1 = j*(j+1+1)*((j+1)^2+1)
  have he : (j+1)^4 = j*(j+1+1)*((j+1)^2+1)+1 := by ring
  omega

private theorem composite_coprime {k : ℕ} (hk : 1 < k) :
    (k^4-1).Coprime k := by
  by_contra hn
  obtain ⟨q, hq, hqN, hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hqp : q ∣ k^4 := hqk.trans (dvd_pow_self k (by decide : 4 ≠ 0))
  have hs : q ∣ k^4-1+1 := by
    rw [Nat.sub_add_cancel (Nat.one_le_pow 4 k (by omega))]
    exact hqp
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqN).mpr hs)

/-- A large prime-power in the full order forces a prime successor factor. -/
theorem large_order_forces_prime_successor {k p e : ℕ} (hk : 1 < k)
    (hp : p.Prime) (he : 0 < e)
    (hsmall : k < (p^e)^2) (hlarge : k^2 < (p^e)^3)
    (h : k^4-1 ∣ 2^k-1)
    (hpe : p^e ∣ orderOf (2 : ZMod (k^4-1))) :
    (k+1).Prime ∨ (k^2+1).Prime := by
  obtain ⟨q, hq, hqN, hqpe⟩ := prime_order_witness (by omega : 0 < k)
    (composite_coprime hk) h hp he hpe
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqN.trans h)
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hmk : p^e ∣ k := hqpe.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hmq : p^e ∣ q-1 := hqpe.trans (ZMod.orderOf_dvd_card_sub_one hne)
  rw [composite_factorization (by omega : 0 < k)] at hqN
  rcases hq.dvd_mul.mp hqN with hq12 | hq3
  · rcases hq.dvd_mul.mp hq12 with hq1 | hq2
    · exact (not_le_of_gt hsmall (square_le_of_dvd_sub_one hk hq.one_lt hq1 hmk hmq)).elim
    · left
      by_contra hn
      have hle := Nat.le_of_dvd (by omega : 0 < k+1) hq2
      have hlt : q < k+1 := by
        by_contra hnl
        have heq : q = k+1 := by omega
        exact hn (heq ▸ hq)
      have hb := square_bound_of_proper_plus_factor hq.one_lt hlt hq2 hmk hmq
      have hm : 0 < p^e := pow_pos hp.pos _
      have hh : (p^e)^2 + 1 ≤ (p^e+1)^2 := by nlinarith
      have hmle : (p^e)^2 ≤ k := by omega
      exact (not_le_of_gt hsmall) hmle
  · right
    by_contra hn
    have hle := Nat.le_of_dvd (by positivity : 0 < k^2+1) hq3
    have hlt : q < k^2+1 := by
      by_contra hnl
      have heq : q = k^2+1 := by omega
      exact hn (heq ▸ hq)
    exact (not_le_of_gt hlarge) (cube_bound_of_proper_square_plus_factor hq.one_lt hlt hq3 hmk hmq)

/-- When both successors are composite, large prime-power contributions can
be removed from the exponent for the entire divisor k^4-1. -/
theorem composite_full_exponent_reduction {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hkr : k = r*p^a)
    (hsmall : k < (p^(b+1))^2) (hlarge : k^2 < (p^(b+1))^3)
    (hn1 : ¬ (k+1).Prime) (hn2 : ¬ (k^2+1).Prime)
    (h : k^4-1 ∣ 2^k-1) : k^4-1 ∣ 2^(r*p^b)-1 := by
  let d := orderOf (2 : ZMod (k^4-1))
  have hd : d ∣ k := orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd h)
  have hn : ¬ p^(b+1) ∣ d := by
    intro hpd
    rcases large_order_forces_prime_successor hk hp (Nat.succ_pos b) hsmall hlarge h hpd with h1 | h2
    · exact hn1 h1
    · exact hn2 h2
  rw [hkr] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  have hib : i ≤ b := by
    by_contra hh
    apply hn
    rw [hxy]
    exact (pow_dvd_pow p (by omega : b+1 ≤ i)).trans (dvd_mul_left _ _)
  have hds : d ∣ r*p^b := by
    rw [hxy]
    exact Nat.mul_dvd_mul hx (pow_dvd_pow p hib)
  have hz : (2 : ZMod (k^4-1))^(r*p^b) = 1 := orderOf_dvd_iff_pow_eq_one.mp hds
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow (r*p^b) 2 (by decide))).mp
  apply (ZMod.natCast_eq_natCast_iff 1 (2^(r*p^b)) (k^4-1)).mp
  simpa using hz.symm

/-- Numerical consequence of removing a large prime-power contribution. -/
theorem composite_full_exponent_bound {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hkr : k = r*p^a)
    (hsmall : k < (p^(b+1))^2) (hlarge : k^2 < (p^(b+1))^3)
    (hn1 : ¬ (k+1).Prime) (hn2 : ¬ (k^2+1).Prime)
    (h : k^4-1 ∣ 2^k-1) : k^4 ≤ 2^(r*p^b) := by
  have hdiv := composite_full_exponent_reduction hk hp hkr hsmall hlarge hn1 hn2 h
  have hr : r ≠ 0 := by
    intro hz
    simp [hz] at hkr
    omega
  have hexp : r*p^b ≠ 0 := mul_ne_zero hr (pow_ne_zero _ hp.ne_zero)
  have hpow : 1 < (2 : ℕ)^(r*p^b) := one_lt_pow₀ (by decide) hexp
  have hle := Nat.le_of_dvd (by omega : 0 < 2^(r*p^b)-1) hdiv
  have hkpow : 0 < k^4 := by positivity
  omega

end HaslerPartial

#print axioms HaslerPartial.large_order_forces_prime_successor
#print axioms HaslerPartial.composite_full_exponent_reduction
#print axioms HaslerPartial.composite_full_exponent_bound

namespace HaslerPartial

private theorem parity_coprime_two_power {p e : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : (2 : ℕ).Coprime (p^e) := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro h
  have hd := Nat.prime_two.dvd_of_dvd_pow h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm

private theorem parity_two_dvd_prime_sub_one {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) : 2 ∣ q-1 := by
  obtain ⟨t, ht⟩ := hq.odd_of_ne_two hq2
  exact ⟨t, by omega⟩

/-- The order of k modulo a prime divisor of k^2+1 is four. -/
private theorem parity_four_dvd_square_successor_prime {k q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q ∣ k^2+1) : 4 ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have hsq : (k : ZMod q)^2 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (k^2+1) q).mpr hqd
    push_cast at hz
    linear_combination hz
  have hne : (k : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0)] at hsq
    exact (neg_ne_zero.mpr one_ne_zero) hsq.symm
  have hfour : (k : ZMod q)^4 = 1 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, hsq] <;> norm_num
  have hnot : ¬ orderOf (k : ZMod q) ∣ 2 := by
    intro h
    have hz := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hsq] at hz
    exact ZMod.neg_one_ne_one hz
  have hd4 := orderOf_dvd_of_pow_eq_one hfour
  change orderOf (k : ZMod q) ∣ 2^2 at hd4
  obtain ⟨i, hi, hd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd4
  have hi2 : i = 2 := by
    by_contra hh
    apply hnot
    rw [hd]
    exact pow_dvd_pow 2 (by omega : i ≤ 1)
  have hd' : orderOf (k : ZMod q) = 4 := by rw [hd, hi2] <;> decide
  simpa only [hd'] using (ZMod.orderOf_dvd_card_sub_one hne)

/-- For an odd prime-power contribution, parity strengthens the predecessor
bound by a factor of four. -/
theorem odd_prime_power_predecessor_bound {k p e : ℕ} (hk : 1 < k)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (h : k^4-1 ∣ 2^k-1)
    (hpe : p^e ∣ orderOf (2 : ZMod (k-1))) : (2*p^e)^2 ≤ k := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have h4 := four_dvd_of_divisibility hk h
    have hle := Nat.le_of_dvd (by omega : 0 < k) h4
    simpa using hle
  have hc : (k-1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨q, hq, hqd, hqpe⟩ := prime_order_witness (by omega : 0 < k) hc
    (sub_one_dvd_of_divisibility h) hp he hpe
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqd.trans (sub_one_dvd_of_divisibility h))
  have hn : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro hh
    subst q
    exact hn (ZMod.natCast_self 2)
  have hmk := hqpe.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hmq := hqpe.trans (ZMod.orderOf_dvd_card_sub_one hn)
  have hc2 := parity_coprime_two_power (e := e) hp hp2
  have h2k : 2 ∣ k := (show 2 ∣ 4 by decide).trans (four_dvd_of_divisibility hk h)
  exact square_le_of_dvd_sub_one hk hq.one_lt hqd
    (hc2.mul_dvd_of_dvd_of_dvd h2k hmk)
    (hc2.mul_dvd_of_dvd_of_dvd (parity_two_dvd_prime_sub_one hq hq2) hmq)

/-- The full order bound gains factors of 4 and 64 for odd prime powers. -/
theorem odd_large_order_forces_prime_successor {k p e : ℕ} (hk : 1 < k)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hsmall : k < (2*p^e)^2) (hlarge : k^2 < (4*p^e)^3)
    (h : k^4-1 ∣ 2^k-1)
    (hpe : p^e ∣ orderOf (2 : ZMod (k^4-1))) :
    (k+1).Prime ∨ (k^2+1).Prime := by
  obtain ⟨q, hq, hqN, hqpe⟩ := prime_order_witness (by omega : 0 < k)
    (composite_coprime hk) h hp he hpe
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqN.trans h)
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro hh
    subst q
    exact hne (ZMod.natCast_self 2)
  have hmk : p^e ∣ k := hqpe.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hmq : p^e ∣ q-1 := hqpe.trans (ZMod.orderOf_dvd_card_sub_one hne)
  have hc2 := parity_coprime_two_power (e := e) hp hp2
  have hc4 : (4 : ℕ).Coprime (p^e) := hc2.pow_left 2
  have h4k := four_dvd_of_divisibility hk h
  have h2k : 2 ∣ k := (show 2 ∣ 4 by decide).trans h4k
  have h2mk := hc2.mul_dvd_of_dvd_of_dvd h2k hmk
  have h2mq := hc2.mul_dvd_of_dvd_of_dvd (parity_two_dvd_prime_sub_one hq hq2) hmq
  rw [composite_factorization (by omega : 0 < k)] at hqN
  rcases hq.dvd_mul.mp hqN with hq12 | hq3
  · rcases hq.dvd_mul.mp hq12 with hq1 | hq2'
    · exact (not_le_of_gt hsmall (square_le_of_dvd_sub_one hk hq.one_lt hq1 h2mk h2mq)).elim
    · left
      by_contra hn
      have hle := Nat.le_of_dvd (by omega : 0 < k+1) hq2'
      have hlt : q < k+1 := by
        by_contra hnl
        have heq : q = k+1 := by omega
        exact hn (heq ▸ hq)
      have hb := square_bound_of_proper_plus_factor hq.one_lt hlt hq2' h2mk h2mq
      have hm : 0 < 2*p^e := Nat.mul_pos (by decide : 0 < (2 : ℕ)) (pow_pos hp.pos e)
      have hh : (2*p^e)^2+1 ≤ (2*p^e+1)^2 := by nlinarith
      exact (not_le_of_gt hsmall (by omega : (2*p^e)^2 ≤ k))
  · right
    by_contra hn
    have hle := Nat.le_of_dvd (by positivity : 0 < k^2+1) hq3
    have hlt : q < k^2+1 := by
      by_contra hnl
      have heq : q = k^2+1 := by omega
      exact hn (heq ▸ hq)
    have h4mq := hc4.mul_dvd_of_dvd_of_dvd
      (parity_four_dvd_square_successor_prime hq hq2 hq3) hmq
    exact (not_le_of_gt hlarge) (cube_bound_of_proper_square_plus_factor hq.one_lt hlt hq3
      (hc4.mul_dvd_of_dvd_of_dvd h4k hmk) h4mq)

/-- Remove odd prime-power factors from the full exponent under the sharper
parity bounds. -/
theorem odd_composite_full_exponent_reduction {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hp2 : p ≠ 2) (hkr : k = r*p^a)
    (hsmall : k < (2*p^(b+1))^2) (hlarge : k^2 < (4*p^(b+1))^3)
    (hn1 : ¬ (k+1).Prime) (hn2 : ¬ (k^2+1).Prime)
    (h : k^4-1 ∣ 2^k-1) : k^4-1 ∣ 2^(r*p^b)-1 := by
  let d := orderOf (2 : ZMod (k^4-1))
  have hd : d ∣ k := orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd h)
  have hn : ¬ p^(b+1) ∣ d := by
    intro hpd
    rcases odd_large_order_forces_prime_successor hk hp hp2 (Nat.succ_pos b) hsmall hlarge h hpd with h1 | h2
    · exact hn1 h1
    · exact hn2 h2
  rw [hkr] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  have hib : i ≤ b := by
    by_contra hh
    apply hn
    rw [hxy]
    exact (pow_dvd_pow p (by omega : b+1 ≤ i)).trans (dvd_mul_left _ _)
  have hds : d ∣ r*p^b := by
    rw [hxy]
    exact Nat.mul_dvd_mul hx (pow_dvd_pow p hib)
  have hz : (2 : ZMod (k^4-1))^(r*p^b) = 1 := orderOf_dvd_iff_pow_eq_one.mp hds
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow (r*p^b) 2 (by decide))).mp
  apply (ZMod.natCast_eq_natCast_iff 1 (2^(r*p^b)) (k^4-1)).mp
  simpa using hz.symm

end HaslerPartial

#print axioms HaslerPartial.odd_prime_power_predecessor_bound
#print axioms HaslerPartial.odd_large_order_forces_prime_successor
#print axioms HaslerPartial.odd_composite_full_exponent_reduction

namespace HaslerPartial

/-- A predecessor congruent to -1 modulo 4 has a prime factor whose
 predecessor is not divisible by 4. -/
theorem predecessor_has_prime_not_one_mod_four {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k-1 ∧ ¬ 4 ∣ q-1 := by
  by_contra hn
  have hm : k-1 ≡ 1 [MOD 4] := by
    apply modEq_one_of_prime_divisors (by omega : k-1 ≠ 0)
    intro q hq hqd
    have h4q : 4 ∣ q-1 := by
      by_contra hnot
      exact hn ⟨q, hq, hqd, hnot⟩
    exact (Nat.modEq_of_dvd' hq.one_lt.le h4q).symm
  have h4 := Nat.mod_eq_zero_of_dvd (four_dvd_of_divisibility hk h)
  change (k-1)%4 = 1%4 at hm
  omega

/-- If the predecessor is not divisible by 3, an odd prime must occur
 in the order of 2 at a predecessor prime not congruent to 1 modulo 4. -/
theorem predecessor_odd_order_witness {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (h3 : ¬ 3 ∣ k-1) :
    ∃ q p : ℕ, q.Prime ∧ q ∣ k-1 ∧ (¬ 4 ∣ q-1) ∧
      p.Prime ∧ p ≠ 2 ∧ p ∣ orderOf (2 : ZMod q) ∧ p ∣ k ∧ (2*p)^2 ≤ k := by
  obtain ⟨q, hq, hqd, h4q⟩ := predecessor_has_prime_not_one_mod_four hk h
  let : Fact q.Prime := ⟨hq⟩
  have hz := pow_two_eq_one_of_dvd (hqd.trans (sub_one_dvd_of_divisibility h))
  let d := orderOf (2 : ZMod q)
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one hz
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
  have hne : (2 : ZMod q) ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : k ≠ 0)] at hz
    exact zero_ne_one hz
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact hne (ZMod.natCast_self 2)
  have hdq : d ∣ q-1 := ZMod.orderOf_dvd_card_sub_one hne
  have hodd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ d := by
    by_contra hn
    have hall : ∀ {p : ℕ}, p.Prime → p ∣ d → p = 2 := by
      intro p hp hpd
      by_contra hp2
      exact hn ⟨p, hp, hp2, hpd⟩
    have hdt : d = 2 ^ d.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd hdpos.ne' hall
    let t := d.primeFactorsList.length
    change d = 2^t at hdt
    have ht : t ≤ 1 := by
      by_contra hh
      apply h4q
      apply dvd_trans _ hdq
      rw [hdt]
      exact pow_dvd_pow 2 (by omega : 2 ≤ t)
    have hd2 : d ∣ 2 := by
      rw [hdt]
      exact pow_dvd_pow 2 ht
    have hsq : (2 : ZMod q)^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
    have hq3 : q ∣ 3 := by
      apply (ZMod.natCast_eq_zero_iff 3 q).mp
      change (3 : ZMod q) = 0
      calc
        (3 : ZMod q) = (2 : ZMod q)^2 - 1 := by ring
        _ = 0 := by rw [hsq, sub_self]
    have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
    exact h3 (heq ▸ hqd)
  obtain ⟨p, hp, hp2, hpd⟩ := hodd
  have hpk := hpd.trans hdk
  have hpq := hpd.trans hdq
  have hc : (2 : ℕ).Coprime p := by
    simpa using (parity_coprime_two_power (e := 1) hp hp2)
  have h2k := (show 2 ∣ 4 by decide).trans (four_dvd_of_divisibility hk h)
  have hbound := square_le_of_dvd_sub_one hk hq.one_lt hqd
    (hc.mul_dvd_of_dvd_of_dvd h2k hpk)
    (hc.mul_dvd_of_dvd_of_dvd (parity_two_dvd_prime_sub_one hq hq2) hpq)
  exact ⟨q, p, hq, hqd, h4q, hp, hp2, hpd, hpk, hbound⟩

/-- If every odd prime dividing k is too large, then k is 1 modulo 3.
 No primality assumptions on k+1 or k^2+1 are required. -/
theorem three_dvd_predecessor_of_large_odd_primes {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1)
    (hlarge : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → k < (2*p)^2) :
    3 ∣ k-1 := by
  by_contra hn
  obtain ⟨q, p, hq, hqd, h4q, hp, hp2, hpd, hpk, hb⟩ :=
    predecessor_odd_order_witness hk h hn
  exact (not_le_of_gt (hlarge p hp hp2 hpk)) hb

/-- In the large-odd-prime case, only two residues modulo 36 survive. -/
theorem residue_of_large_odd_primes {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1)
    (hlarge : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → k < (2*p)^2) :
    k % 36 = 4 ∨ k % 36 = 16 := by
  have h3 := three_dvd_predecessor_of_large_odd_primes hk h hlarge
  have h4 := four_dvd_of_divisibility hk h
  have h9 : ¬ 9 ∣ k-1 := fun hd =>
    (hasler_small_square_exclusions hk h).1 (hd.trans (Nat.sub_one_dvd_pow_sub_one k 4))
  omega

end HaslerPartial

#print axioms HaslerPartial.predecessor_has_prime_not_one_mod_four
#print axioms HaslerPartial.predecessor_odd_order_witness
#print axioms HaslerPartial.three_dvd_predecessor_of_large_odd_primes
#print axioms HaslerPartial.residue_of_large_odd_primes

namespace HaslerPartial

/-- When every odd prime factor of k is large, the predecessor order is dyadic. -/
theorem predecessor_order_is_dyadic_of_large_odd_primes {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1)
    (hlarge : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → k < (2*p)^2) :
    ∃ t : ℕ, orderOf (2 : ZMod (k-1)) = 2^t := by
  let d := orderOf (2 : ZMod (k-1))
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one
    (pow_two_eq_one_of_dvd (sub_one_dvd_of_divisibility h))
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
  have hall : ∀ {p : ℕ}, p.Prime → p ∣ d → p = 2 := by
    intro p hp hpd
    by_contra hp2
    have hbound := odd_prime_power_predecessor_bound (e := 1) hk hp hp2 h
      (by simpa [d] using hpd)
    have hsmall : (2*p)^2 ≤ k := by simpa using hbound
    exact (not_le_of_gt (hlarge p hp hp2 (hpd.trans hdk))) hsmall
  exact ⟨d.primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd hdpos.ne' hall⟩

/-- A dyadic predecessor order forces a whole ladder of gcd congruences. -/
theorem predecessor_dyadic_gcd_congruence {k t : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) (s : ℕ) :
    (k-1).gcd (2^(2^s)-1) ≡ k-1 [MOD 2^(s+1)] := by
  have hz : (2 : ZMod (k-1))^(2^t) = 1 := by
    rw [← ht]
    exact pow_orderOf_eq_one _
  have hd : k-1 ∣ 2^(2^t)-1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow (2^t) 2 (by decide))).mp
    apply (ZMod.natCast_eq_natCast_iff 1 (2^(2^t)) (k-1)).mp
    simpa using hz.symm
  by_cases hst : s < t
  · have h2k := (show 2 ∣ 4 by decide).trans (four_dvd_of_divisibility hk h)
    have hc := coprime_sub_one_of_dvd hk.le Nat.prime_two h2k
    simpa using (gcd_mersenne_mod_prime_pow (n := k-1) (r := 1)
      (p := 2) (a := t) (b := s) (by omega) (by decide) Nat.prime_two hst hc
      (by simpa using hd))
  · obtain ⟨u, hu⟩ : (2:ℕ)^t ∣ 2^s := pow_dvd_pow 2 (by omega)
    have hd' : k-1 ∣ 2^(2^s)-1 := by
      rw [hu, pow_mul]
      exact hd.trans (Nat.sub_one_dvd_pow_sub_one (2^(2^t)) u)
    have hg : (k-1).gcd (2^(2^s)-1) = k-1 :=
      Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl _) hd')
    rw [hg]

/-- If 8 divides k and the predecessor order is dyadic, 15 divides k-1. -/
theorem fifteen_dvd_predecessor_of_dyadic_order {k t : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (h8 : 8 ∣ k)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) : 15 ∣ k-1 := by
  have hm := predecessor_dyadic_gcd_congruence hk h ht 2
  change (k-1).gcd 15 % 8 = (k-1) % 8 at hm
  have hkm := Nat.mod_eq_zero_of_dvd h8
  have hrem : (k-1)%8 = 7 := by omega
  rw [hrem] at hm
  have hd := Nat.gcd_dvd_right (k-1) 15
  have hle := Nat.le_of_dvd (by decide : 0 < 15) hd
  have he : (k-1).gcd 15 = 15 := by
    generalize (k-1).gcd 15 = d at hm hd hle ⊢
    interval_cases d <;> (try norm_num at hm) <;> (try norm_num at hd) <;> norm_num
  exact he ▸ Nat.gcd_dvd_left (k-1) 15

/-- The next rung of the dyadic ladder forces 255 to divide k-1. -/
theorem two_fifty_five_dvd_predecessor_of_dyadic_order {k t : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (h32 : 32 ∣ k)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) : 255 ∣ k-1 := by
  have hm := predecessor_dyadic_gcd_congruence hk h ht 4
  change (k-1).gcd 65535 % 32 = (k-1) % 32 at hm
  have hkm := Nat.mod_eq_zero_of_dvd h32
  have hrem : (k-1)%32 = 31 := by omega
  rw [hrem] at hm
  have hd := Nat.gcd_dvd_right (k-1) 65535
  obtain ⟨a,b,ha,hb,hab⟩ := dvd_mul.mp (show (k-1).gcd 65535 ∣ (3*5)*(17*257) from hd)
  obtain ⟨x,y,hx,hy,rfl⟩ := dvd_mul.mp ha
  obtain ⟨z,w,hz,hw,rfl⟩ := dvd_mul.mp hb
  rw [hab] at hm
  have hh : 255 ∣ (k-1).gcd 65535 := by
    rw [hab]
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hx with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hy with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hz with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp hw with rfl | rfl <;>
    (try norm_num at hm) <;> norm_num
  exact hh.trans (Nat.gcd_dvd_left _ _)

end HaslerPartial

#print axioms HaslerPartial.predecessor_order_is_dyadic_of_large_odd_primes
#print axioms HaslerPartial.predecessor_dyadic_gcd_congruence
#print axioms HaslerPartial.fifteen_dvd_predecessor_of_dyadic_order
#print axioms HaslerPartial.two_fifty_five_dvd_predecessor_of_dyadic_order

namespace HaslerPartial

/-- A dyadic order bounded by 2^s yields a fixed Mersenne divisor. -/
theorem predecessor_dvd_mersenne_of_dyadic_order {k t s : ℕ}
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) (hts : t ≤ s) :
    k-1 ∣ 2^(2^s)-1 := by
  have hz : (2 : ZMod (k-1))^(2^t) = 1 := by
    rw [← ht]
    exact pow_orderOf_eq_one _
  have hd : k-1 ∣ 2^(2^t)-1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow (2^t) 2 (by decide))).mp
    apply (ZMod.natCast_eq_natCast_iff 1 (2^(2^t)) (k-1)).mp
    simpa using hz.symm
  obtain ⟨u,hu⟩ : (2:ℕ)^t ∣ 2^s := pow_dvd_pow 2 hts
  rw [hu, pow_mul]
  exact hd.trans (Nat.sub_one_dvd_pow_sub_one (2^(2^t)) u)

/-- Every divisor of the quotient (2^64-1)/255 is 1 modulo 128. -/
theorem mersenne64_quotient_divisor_mod128 {r : ℕ}
    (hr : r ∣ 257 * 65537 * 641 * 6700417) : r ≡ 1 [MOD 128] := by
  have hr0 : r ≠ 0 := by
    intro he
    subst r
    norm_num at hr
  apply modEq_one_of_prime_divisors hr0
  intro q hq hqr
  have hd := hqr.trans hr
  rcases hq.dvd_mul.mp hd with hd | hd
  · rcases hq.dvd_mul.mp hd with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 257)).mp hd
        subst q
        decide
      · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 65537)).mp hd
        subst q
        decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 641)).mp hd
      subst q
      decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6700417)).mp hd
    subst q
    decide

/-- In the dyadic predecessor-order case, 32 | k already implies 128 | k. -/
theorem dyadic_order_forces_128 {k t : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (h32 : 32 ∣ k)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) : 128 ∣ k := by
  by_contra h128
  have hdk : (2:ℕ)^t ∣ k := by
    rw [← ht]
    exact orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd (sub_one_dvd_of_divisibility h))
  have ht6 : t ≤ 6 := by
    by_contra hn
    have hh : (2:ℕ)^7 ∣ 2^t := pow_dvd_pow 2 (by omega)
    exact h128 (hh.trans hdk)
  have hd : k-1 ∣ 2^64-1 := predecessor_dvd_mersenne_of_dyadic_order (s := 6) ht ht6
  obtain ⟨r,hr⟩ := two_fifty_five_dvd_predecessor_of_dyadic_order hk h h32 ht
  have hprod : 255*r ∣ 255*(257*65537*641*6700417) := by
    rw [← hr]
    exact hd
  have hrd : r ∣ 257*65537*641*6700417 :=
    (mul_dvd_mul_iff_left (by decide : (255:ℕ) ≠ 0)).mp hprod
  have hm := (mersenne64_quotient_divisor_mod128 hrd).mul_left 255
  rw [← hr] at hm
  change (k-1)%128 = (255*1)%128 at hm
  norm_num at hm
  apply h128
  apply Nat.dvd_of_mod_eq_zero
  omega

/-- With dyadic predecessor order, the only solutions not divisible by 128
are already in the conjectured family. -/
theorem dyadic_order_classification_below_128_dvd {k t : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (h128 : ¬ 128 ∣ k)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) :
    ∃ n : ℕ, 2 ≤ n ∧ k = 2^(2^n) := by
  have h32 : ¬ 32 ∣ k := fun hh => h128 (dyadic_order_forces_128 hk h hh ht)
  have hdk : (2:ℕ)^t ∣ k := by
    rw [← ht]
    exact orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd (sub_one_dvd_of_divisibility h))
  have ht4 : t ≤ 4 := by
    by_contra hn
    have hh : (2:ℕ)^5 ∣ 2^t := pow_dvd_pow 2 (by omega)
    exact h32 (hh.trans hdk)
  have hd : k-1 ∣ 65535 := predecessor_dvd_mersenne_of_dyadic_order (s := 4) ht ht4
  obtain ⟨u,hu⟩ := power_two_of_small_period hk h hd
  rw [hu] at h
  obtain ⟨n,hn,hn'⟩ := classification_of_power_two h
  exact ⟨n,hn,by rw [hu,hn']⟩

/-- A counterexample not divisible by 128 must have a small odd prime factor. -/
theorem small_odd_prime_of_counterexample_not_128_dvd {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (h128 : ¬ 128 ∣ k)
    (hnot : ¬ ∃ n : ℕ, 2 ≤ n ∧ k = 2^(2^n)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ k ∧ (2*p)^2 ≤ k := by
  by_contra hn
  have hlarge : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → k < (2*p)^2 := by
    intro p hp hp2 hpk
    by_contra hsmall
    exact hn ⟨p,hp,hp2,hpk,by omega⟩
  obtain ⟨t,ht⟩ := predecessor_order_is_dyadic_of_large_odd_primes hk h hlarge
  exact hnot (dyadic_order_classification_below_128_dvd hk h h128 ht)

end HaslerPartial

#print axioms HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order
#print axioms HaslerPartial.mersenne64_quotient_divisor_mod128
#print axioms HaslerPartial.dyadic_order_forces_128
#print axioms HaslerPartial.dyadic_order_classification_below_128_dvd
#print axioms HaslerPartial.small_odd_prime_of_counterexample_not_128_dvd

namespace HaslerPartial

/-- Remove excess p-powers from an exponent once the order excludes them. -/
private theorem individual_trim {n k r p a b : ℕ}
    (hp : p.Prime) (hkr : k = r*p^a) (h : n ∣ 2^k-1)
    (hn : ¬ p^(b+1) ∣ orderOf (2 : ZMod n)) : n ∣ 2^(r*p^b)-1 := by
  let d := orderOf (2 : ZMod n)
  have hd : d ∣ k := orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd h)
  rw [hkr] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  have hib : i ≤ b := by
    by_contra hh
    apply hn
    change p^(b+1) ∣ d
    rw [hxy]
    exact (pow_dvd_pow p (by omega : b+1 ≤ i)).trans (dvd_mul_left _ _)
  have hds : d ∣ r*p^b := by
    rw [hxy]
    exact Nat.mul_dvd_mul hx (pow_dvd_pow p hib)
  have hz : (2 : ZMod n)^(r*p^b) = 1 := orderOf_dvd_iff_pow_eq_one.mp hds
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow (r*p^b) 2 (by decide))).mp
  apply (ZMod.natCast_eq_natCast_iff 1 (2^(r*p^b)) n).mp
  simpa using hz.symm

/-- Strengthened predecessor reduction for an odd prime. -/
theorem odd_predecessor_individual_reduction {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hp2 : p ≠ 2) (hkr : k = r*p^a)
    (hsmall : k < (2*p^(b+1))^2) (h : k^4-1 ∣ 2^k-1) :
    k-1 ∣ 2^(r*p^b)-1 := by
  apply individual_trim hp hkr (sub_one_dvd_of_divisibility h)
  intro hpd
  exact (not_le_of_gt hsmall) (odd_prime_power_predecessor_bound hk hp hp2 h hpd)

/-- Reduce the successor exponent without assuming k^2+1 composite. -/
theorem odd_successor_individual_reduction {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hp2 : p ≠ 2) (hkr : k = r*p^a)
    (hsmall : k < (2*p^(b+1))^2) (hn : ¬ (k+1).Prime)
    (h : k^4-1 ∣ 2^k-1) : k+1 ∣ 2^(r*p^b)-1 := by
  have hplus := eight_add_one_dvd (by omega : 0 < k) h
  have hc : (k+1).Coprime k := by
    by_contra hc
    obtain ⟨q,hq,hq1,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqk).mpr hq1)
  apply individual_trim hp hkr hplus
  intro hpd
  obtain ⟨q,hq,hqd,hqpe⟩ := prime_order_witness (by omega : 0 < k) hc
    hplus hp (Nat.succ_pos b) hpd
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqd.trans hplus)
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact hne (ZMod.natCast_self 2)
  have hmk := hqpe.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hmq := hqpe.trans (ZMod.orderOf_dvd_card_sub_one hne)
  have hc2 := parity_coprime_two_power (e := b+1) hp hp2
  have h2k : 2 ∣ k := (show 2 ∣ 4 by decide).trans (four_dvd_of_divisibility hk h)
  have hlt : q < k+1 := by
    have hle := Nat.le_of_dvd (by omega : 0 < k+1) hqd
    by_contra hh
    have heq : q = k+1 := by omega
    exact hn (heq ▸ hq)
  have hb := square_bound_of_proper_plus_factor hq.one_lt hlt hqd
    (hc2.mul_dvd_of_dvd_of_dvd h2k hmk)
    (hc2.mul_dvd_of_dvd_of_dvd (parity_two_dvd_prime_sub_one hq hq2) hmq)
  have hm : 0 < 2*p^(b+1) := Nat.mul_pos (by decide) (pow_pos hp.pos _)
  have hh : (2*p^(b+1))^2+1 ≤ (2*p^(b+1)+1)^2 := by nlinarith
  exact (not_le_of_gt hsmall) (by omega : (2*p^(b+1))^2 ≤ k)

/-- Reduce the quadratic successor exponent without assuming k+1 composite. -/
theorem odd_square_successor_individual_reduction {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hp2 : p ≠ 2) (hkr : k = r*p^a)
    (hlarge : k^2 < (4*p^(b+1))^3) (hn : ¬ (k^2+1).Prime)
    (h : k^4-1 ∣ 2^k-1) : k^2+1 ∣ 2^(r*p^b)-1 := by
  have hs := square_add_one_dvd_of_divisibility h
  have hc : (k^2+1).Coprime k := by
    by_contra hc
    obtain ⟨q,hq,hq1,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hqk2 := hqk.trans (dvd_pow_self k (by decide : 2 ≠ 0))
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqk2).mpr hq1)
  apply individual_trim hp hkr hs
  intro hpd
  obtain ⟨q,hq,hqd,hqpe⟩ := prime_order_witness (by omega : 0 < k) hc
    hs hp (Nat.succ_pos b) hpd
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqd.trans hs)
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact hne (ZMod.natCast_self 2)
  have hmk := hqpe.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hmq := hqpe.trans (ZMod.orderOf_dvd_card_sub_one hne)
  have hc4 : (4 : ℕ).Coprime (p^(b+1)) :=
    (parity_coprime_two_power (e := b+1) hp hp2).pow_left 2
  have hlt : q < k^2+1 := by
    have hle := Nat.le_of_dvd (by positivity : 0 < k^2+1) hqd
    by_contra hh
    have heq : q = k^2+1 := by omega
    exact hn (heq ▸ hq)
  exact (not_le_of_gt hlarge) (cube_bound_of_proper_square_plus_factor hq.one_lt hlt hqd
    (hc4.mul_dvd_of_dvd_of_dvd (four_dvd_of_divisibility hk h) hmk)
    (hc4.mul_dvd_of_dvd_of_dvd (parity_four_dvd_square_successor_prime hq hq2 hqd) hmq))

/-- The predecessor and quadratic successor are coprime for even k. -/
private theorem individual_coprime_minus_square {k : ℕ} (hk : 1 < k)
    (h2 : 2 ∣ k) : (k-1).Coprime (k^2+1) := by
  by_contra hc
  obtain ⟨q,hq,hq1,hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hm : 1 ≡ k [MOD q] := Nat.modEq_of_dvd' hk.le hq1
  have hm2 : 2 ≡ k^2+1 [MOD q] := by simpa using (hm.pow 2).add_right 1
  have hqd : q ∣ 2 := Nat.modEq_zero_iff_dvd.mp
    (hm2.trans (Nat.modEq_zero_iff_dvd.mpr hq2))
  have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqd
  subst q
  omega

/-- Reduce a degree-three divisor even when the linear successor is prime. -/
theorem odd_predecessor_square_product_reduction {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hp2 : p ≠ 2) (hkr : k = r*p^a)
    (hsmall : k < (2*p^(b+1))^2) (hlarge : k^2 < (4*p^(b+1))^3)
    (hn : ¬ (k^2+1).Prime) (h : k^4-1 ∣ 2^k-1) :
    (k-1)*(k^2+1) ∣ 2^(r*p^b)-1 := by
  have hm := odd_predecessor_individual_reduction hk hp hp2 hkr hsmall h
  have hs := odd_square_successor_individual_reduction hk hp hp2 hkr hlarge hn h
  have h2 : 2 ∣ k := (show 2 ∣ 4 by decide).trans (four_dvd_of_divisibility hk h)
  exact (individual_coprime_minus_square hk h2).mul_dvd_of_dvd_of_dvd hm hs

end HaslerPartial

#print axioms HaslerPartial.odd_predecessor_individual_reduction
#print axioms HaslerPartial.odd_successor_individual_reduction
#print axioms HaslerPartial.odd_square_successor_individual_reduction
#print axioms HaslerPartial.odd_predecessor_square_product_reduction

namespace HaslerPartial

/-- Quadratic reciprocity supplies a nonsquare in the quadratic successor. -/
theorem jacobi_quadratic_successor_neg {k : ℕ} (hk : k % 8 = 4) :
    jacobiSym (↑(k+1 : ℕ) : ℤ) (k^2+1) = -1 := by
  have ho : Odd (k+1) := ⟨k/2, by omega⟩
  have h2 : 2 ∣ k := by omega
  have h2sq : 2 ∣ k^2 := h2.trans (dvd_pow_self k (by decide : 2 ≠ 0))
  have hosq : Odd (k^2+1) := by
    obtain ⟨x,hx⟩ := h2sq
    exact ⟨x, by omega⟩
  have h4 : (k+1)%4 = 1 := by omega
  have hmod : (↑(k^2+1 : ℕ) : ℤ) % (↑(k+1 : ℕ) : ℤ) = (2 : ℤ) % (↑(k+1 : ℕ) : ℤ) := by
    push_cast
    rw [show (k:ℤ)^2+1 = 2+((k:ℤ)+1)*((k:ℤ)-1) by ring]
    simp [Int.add_emod, Int.mul_emod]
  calc
    jacobiSym (↑(k+1 : ℕ) : ℤ) (k^2+1) = jacobiSym (↑(k^2+1 : ℕ) : ℤ) (k+1) :=
      jacobiSym.quadratic_reciprocity_one_mod_four h4 hosq
    _ = jacobiSym 2 (k+1) := jacobiSym.mod_left' hmod
    _ = -1 := by
      rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight]
      have h8 : (k+1)%8 = 5 := by omega
      have hodd : (k+1)%2 = 1 := by omega
      simp [h8, hodd]

/-- If k = 4 (mod 8), every prime divisor q = 1 (mod 16) of k²+1
makes k+1 a square modulo q under Hasler's divisibility hypothesis. -/
theorem square_of_successor_at_prime_one_mod_sixteen {k q : ℕ}
    (hk : k % 8 = 4) (hq : q.Prime) (hq16 : q % 16 = 1)
    (hqd : q ∣ k^2+1) (h : k^4-1 ∣ 2^k-1) :
    IsSquare ((↑(k+1) : ZMod q)) := by
  let : Fact q.Prime := ⟨hq⟩
  let u := k/4
  let v := q/16
  have hku : k = 4*u := by dsimp [u]; omega
  have hu : u = 2*(u/2)+1 := by dsimp [u]; omega
  have hqv : q = 16*v+1 := by dsimp [v]; omega
  have hqhalf : q/2 = 8*v := by omega
  have hc : ((k^2+1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
  push_cast at hc
  have hk2 : (k : ZMod q)^2 = -1 := by linear_combination hc
  have hk4 : (k : ZMod q)^4 = 1 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, hk2] <;> norm_num
  have hkpow : (k : ZMod q)^k = 1 := by
    calc
      (k : ZMod q)^k = (k : ZMod q)^(4*u) := congrArg (fun n : ℕ => (k : ZMod q)^n) hku
      _ = 1 := by rw [pow_mul, hk4, one_pow]
  have hpow : (2 : ZMod q)^k = 1 := pow_two_eq_one_of_dvd (hqd.trans (square_add_one_dvd_of_divisibility h))
  let z : ZMod q := ↑(k+1 : ℕ)
  have hz2 : z^2 = 2*(k : ZMod q) := by
    dsimp [z]
    push_cast
    linear_combination hc
  have hzpow : z^(2*k) = 1 := by
    rw [pow_mul, hz2, mul_pow, hpow, hkpow, mul_one]
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : 2*k ≠ 0)] at hzpow
    exact zero_ne_one hzpow
  let y := z^(q/2)
  have hy2 : y^2 = 1 := by
    dsimp [y]
    rw [← pow_mul, show q/2*2 = q-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hz0
  have hyu : y^u = 1 := by
    dsimp [y]
    rw [← pow_mul, show q/2*u = (2*k)*v by rw [hqhalf, hku]; ring]
    rw [pow_mul, hzpow, one_pow]
  have hyy : y^u = y := by
    calc
      y^u = y^(2*(u/2)+1) := congrArg (fun n : ℕ => y^n) hu
      _ = y := by rw [pow_succ, pow_mul, hy2, one_pow, one_mul]
  exact (ZMod.euler_criterion q hz0).mpr (hyy.symm.trans hyu)

/-- At least one prime factor of k²+1 has a restricted residue modulo 16. -/
theorem quadratic_successor_prime_witness {k : ℕ} (hk : k % 8 = 4)
    (h : k^4-1 ∣ 2^k-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k^2+1 ∧ q%16 ≠ 1 := by
  obtain ⟨q,hq,hqd,hj⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (jacobi_quadratic_successor_neg hk)
  refine ⟨q,hq,hqd,?_⟩
  intro hq16
  have hs := square_of_successor_at_prime_one_mod_sixteen hk hq hq16 hqd h
  exact (ZMod.nonsquare_of_jacobiSym_eq_neg_one hj) (by simpa only [Int.cast_natCast] using hs)

/-- The prime quadratic successor case is impossible when v₂(k)=2. -/
theorem quadratic_successor_composite_of_four_mod_eight {k : ℕ}
    (hk : k % 8 = 4) (h : k^4-1 ∣ 2^k-1) : ¬ (k^2+1).Prime := by
  intro hp
  obtain ⟨q,hq,hqd,hq16⟩ := quadratic_successor_prime_witness hk h
  have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqd
  have hk4 : 4 ∣ k := by omega
  have hm : (k^2+1)%16 = 1 := by
    obtain ⟨j,hj⟩ := hk4
    rw [hj]
    have he : (4*j)^2+1 = 16*(j^2)+1 := by ring
    rw [he]
    omega
  exact hq16 (by simpa only [heq] using hm)


/-- For v₂(k)=2 the earlier degree-three reduction no longer needs a
compositeness hypothesis on k²+1. -/
theorem four_mod_eight_product_reduction {k r p a b : ℕ}
    (hk : 1 < k) (hk8 : k % 8 = 4) (hp : p.Prime) (hp2 : p ≠ 2)
    (hkr : k = r*p^a) (hsmall : k < (2*p^(b+1))^2)
    (hlarge : k^2 < (4*p^(b+1))^3) (h : k^4-1 ∣ 2^k-1) :
    (k-1)*(k^2+1) ∣ 2^(r*p^b)-1 :=
  odd_predecessor_square_product_reduction hk hp hp2 hkr hsmall hlarge
    (quadratic_successor_composite_of_four_mod_eight hk8 h) h

end HaslerPartial

#print axioms HaslerPartial.jacobi_quadratic_successor_neg
#print axioms HaslerPartial.square_of_successor_at_prime_one_mod_sixteen
#print axioms HaslerPartial.quadratic_successor_prime_witness
#print axioms HaslerPartial.quadratic_successor_composite_of_four_mod_eight

#print axioms HaslerPartial.four_mod_eight_product_reduction

namespace HaslerPartial

private theorem square_plus_one_not_square (k t : ℕ) (hk : 0 < k) :
    k^2+1 ≠ t^2 := by
  intro he
  by_cases ht : t ≤ k
  · have hb := pow_le_pow_left' ht 2
    omega
  · have hb := pow_le_pow_left' (show k+1 ≤ t by omega) 2
    rw [show (k+1)^2 = k^2+2*k+1 by ring] at hb
    omega

private theorem odd_fourth_power_mod16 (x : Fin 16) :
    x.val % 2 = 1 → x.val^4 % 16 = 1 := by
  revert x
  decide

private theorem odd_exponent_mod16 (x : Fin 16) (y : Fin 4) :
    y.val % 2 = 1 → x.val^y.val % 16 = 1 → x.val = 1 := by
  revert x y
  decide

/-- An odd power congruent to one modulo 16 has base congruent to one. -/
theorem base_one_mod16_of_odd_power {q a : ℕ} (hq : q % 2 = 1)
    (ha : a % 2 = 1) (hpow : q^a % 16 = 1) : q % 16 = 1 := by
  have hqr : q ≡ q%16 [MOD 16] := by
    change q%16 = (q%16)%16
    rw [Nat.mod_mod]
  have hqrOdd : (q%16)%2 = 1 := by omega
  have hfour : (q%16)^4 ≡ 1 [MOD 16] :=
    odd_fourth_power_mod16 ⟨q%16, Nat.mod_lt _ (by decide)⟩ hqrOdd
  have hper : q^4 ≡ 1 [MOD 16] := (hqr.pow 4).trans hfour
  have hred : q^a ≡ (q%16)^(a%4) [MOD 16] :=
    (eight_period_reduce (a := a) hper).trans (hqr.pow (a%4))
  have hpow' : q^a ≡ 1 [MOD 16] := by
    change q^a % 16 = 1 % 16
    simpa using hpow
  have hre' : (q%16)^(a%4) ≡ 1 [MOD 16] := hred.symm.trans hpow'
  have hre : (q%16)^(a%4)%16 = 1 := by
    change (q%16)^(a%4)%16 = 1 % 16 at hre'
    simpa using hre'
  have ha4odd : (a % 4) % 2 = 1 := by omega
  exact odd_exponent_mod16 ⟨q%16, Nat.mod_lt _ (by decide)⟩
    ⟨a%4, Nat.mod_lt _ (by decide)⟩ ha4odd hre

/-- The quadratic successor cannot be a prime power when v₂(k)=2. -/
theorem no_prime_power_quadratic_successor_of_four_mod_eight {k q a : ℕ}
    (hk : k % 8 = 4) (hq : q.Prime) (ha : 0 < a)
    (he : k^2+1 = q^a) (h : k^4-1 ∣ 2^k-1) : False := by
  have hkp : 0 < k := by omega
  have haodd : a % 2 = 1 := by
    by_contra hn
    have hae : a = (a/2)*2 := by omega
    apply square_plus_one_not_square k (q^(a/2)) hkp
    calc
      k^2+1 = q^a := he
      _ = q^((a/2)*2) := congrArg (fun n : ℕ => q^n) hae
      _ = (q^(a/2))^2 := pow_mul q (a/2) 2
  have hqd : q ∣ k^2+1 := he.symm ▸ dvd_pow_self q ha.ne'
  have hq2 : q ≠ 2 := by
    intro hz
    subst q
    have h2k : 2 ∣ k := by omega
    have h2sq : 2 ∣ k^2 := h2k.trans (dvd_pow_self k (by decide))
    omega
  have hqodd : q%2 = 1 := by
    obtain ⟨j,hj⟩ := hq.odd_of_ne_two hq2
    omega
  have hk16 : (k^2+1)%16 = 1 := by
    obtain ⟨j,hj⟩ : 4 ∣ k := by omega
    rw [hj, show (4*j)^2+1 = 16*(j^2)+1 by ring]
    omega
  have hq16 : q%16 = 1 := base_one_mod16_of_odd_power hqodd haodd (he ▸ hk16)
  obtain ⟨p,hp,hpd,hp16⟩ := quadratic_successor_prime_witness hk h
  have hpq : p ∣ q := hp.dvd_of_dvd_pow (he ▸ hpd)
  have hpEq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  exact hp16 (hpEq.symm ▸ hq16)

/-- A prime witnessing the Jacobi obstruction has a distinct companion prime. -/
theorem two_distinct_quadratic_successor_primes_of_four_mod_eight {k : ℕ}
    (hk : k%8 = 4) (h : k^4-1 ∣ 2^k-1) :
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ q ∣ k^2+1 ∧ p ∣ k^2+1 ∧
      q%16 ≠ 1 ∧ p ≠ q := by
  obtain ⟨q,hq,hqd,hq16⟩ := quadratic_successor_prime_witness hk h
  have hex : ∃ p : ℕ, p.Prime ∧ p ∣ k^2+1 ∧ p ≠ q := by
    by_contra! hn
    let t := (k^2+1).primeFactorsList.length
    have he : k^2+1 = q^t := Nat.eq_prime_pow_of_unique_prime_dvd
      (by positivity) (fun {_} hp hd => hn _ hp hd)
    have ht : 0 < t := by
      by_contra! hz
      have ht0 : t = 0 := by omega
      rw [ht0, pow_zero] at he
      have hkp : 0 < k := by omega
      have hsq : 0 < k^2 := pow_pos hkp 2
      omega
    exact no_prime_power_quadratic_successor_of_four_mod_eight hk hq ht he h
  obtain ⟨p,hp,hpd,hpq⟩ := hex
  exact ⟨q,p,hq,hp,hqd,hpd,hq16,hpq⟩

/-- The cofactor bound now applies to every positive prime-power factorization
of the quadratic successor in the exact v₂(k)=2 case, with no r>1 hypothesis. -/
theorem quadratic_successor_cofactor_bound_of_four_mod_eight {k r q a : ℕ}
    (hk : k%8 = 4) (hq : q.Prime) (ha : 0 < a)
    (he : k^2+1 = r*q^a) (h : k^4-1 ∣ 2^k-1) :
    1 < r ∧ k^2+1 ≤ r*(2^(r-1)-1) := by
  have hr : 1 < r := by
    by_contra! hn
    interval_cases r
    · simp at he
    · exact no_prime_power_quadratic_successor_of_four_mod_eight hk hq ha
        (by simpa using he) h
  exact ⟨hr, plus_cofactor_bound (by omega : 1 < k) (by decide : 0 < (2:ℕ))
    hr hq ha he (square_add_one_dvd_of_divisibility h)⟩

end HaslerPartial

#print axioms HaslerPartial.base_one_mod16_of_odd_power
#print axioms HaslerPartial.no_prime_power_quadratic_successor_of_four_mod_eight
#print axioms HaslerPartial.two_distinct_quadratic_successor_primes_of_four_mod_eight
#print axioms HaslerPartial.quadratic_successor_cofactor_bound_of_four_mod_eight

namespace HaslerPartial

/-- A solution whose odd part is prime has no small odd part. -/
theorem prime_odd_part_gt_55 {p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (2^b*p)^4-1 ∣ 2^(2^b*p)-1) : 55 < p := by
  have ho : p % 2 = 1 := by
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2
    omega
  have h' : (p*2^b)^4-1 ∣ 2^(p*2^b)-1 := by simpa [Nat.mul_comm] using h
  exact (odd_part_up_to_55 ho h').resolve_left hp.ne_one

/-- If the odd part is a single prime, the exact 2-adic valuation of any
solution must be at least seven. This excludes all six smaller valuations. -/
theorem prime_odd_part_requires_seven {p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (2^b*p)^4-1 ∣ 2^(2^b*p)-1) : 7 ≤ b := by
  let k := 2^b*p
  have hp55 := prime_odd_part_gt_55 hp hp2 h
  have htwo : 1 ≤ (2:ℕ)^b := Nat.one_le_pow b 2 (by decide)
  have hk : 1 < k := by
    have hle := Nat.mul_le_mul_right p htwo
    dsimp [k]
    omega
  have hpk : p ∣ k := dvd_mul_left _ _
  by_contra! hb
  have hpow : (2:ℕ)^b ≤ 64 := by
    have hb6 : b ≤ 6 := by omega
    interval_cases b <;> decide
  have h128 : ¬ 128 ∣ k := by
    intro hd
    have hc : (128:ℕ).Coprime p := by
      have hc2 : (2:ℕ).Coprime p := by
        simpa using (parity_coprime_two_power (e := 1) hp hp2)
      exact hc2.pow_left 7
    change 128 ∣ 2^b*p at hd
    rw [Nat.mul_comm] at hd
    have hd' := hc.dvd_mul_left.mp hd
    have hle := Nat.le_of_dvd (pow_pos (by decide : 0 < (2:ℕ)) b) hd'
    omega
  have hnot : ¬ ∃ n : ℕ, 2 ≤ n ∧ k = 2^(2^n) := by
    rintro ⟨n,hn,he⟩
    rw [he] at hpk
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpk))
  obtain ⟨q,hq,hq2,hqk,hbound⟩ := small_odd_prime_of_counterexample_not_128_dvd hk h h128 hnot
  change q ∣ 2^b*p at hqk
  have hqp : q = p := by
    rcases hq.dvd_mul.mp hqk with hd | hd
    · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))).elim
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  rw [hqp] at hbound
  change (2*p)^2 ≤ 2^b*p at hbound
  have hle := Nat.mul_le_mul_right p hpow
  have hp17 := Nat.mul_le_mul_right p (show 17 ≤ p by omega)
  nlinarith [hp.pos]

/-- The prime odd part of any solution with p greater than one quarter of
its dyadic factor is bounded by a single Mersenne number. -/
theorem prime_odd_part_mersenne_bound {p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hlarge : (2:ℕ)^b < 4*p) (h : (2^b*p)^4-1 ∣ 2^(2^b*p)-1) :
    2^b*p ≤ 2^(2^b) := by
  let k := 2^b*p
  have htwo : 1 ≤ (2:ℕ)^b := Nat.one_le_pow b 2 (by decide)
  have hk : 1 < k := by
    have hle := Nat.mul_le_mul_right p htwo
    dsimp [k]
    have hp1 := hp.one_lt
    omega
  have hsmall : k < (2*p)^2 := by
    have hh := Nat.mul_lt_mul_of_pos_right hlarge hp.pos
    dsimp [k]
    nlinarith
  have he : k = 2^b*p^1 := by simp [k]
  have hd := odd_predecessor_individual_reduction (b := 0) hk hp hp2 he
    (by simpa using hsmall) h
  simp only [pow_zero, mul_one] at hd
  have hpos : 1 < (2:ℕ)^(2^b) := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have hle := Nat.le_of_dvd (by omega : 0 < 2^(2^b)-1) hd
  change k ≤ 2^(2^b)
  omega

end HaslerPartial

#print axioms HaslerPartial.prime_odd_part_gt_55
#print axioms HaslerPartial.prime_odd_part_requires_seven
#print axioms HaslerPartial.prime_odd_part_mersenne_bound

namespace HaslerPartial

/-- Binary modular exponentiation with an explicit bit budget. The proof
below justifies all the closed arithmetic checks without native_decide. -/
private def certPow {m : ℕ} (a : ZMod m) : ℕ → ℕ → ZMod m
  | 0, _ => 1
  | f+1, n =>
    if n % 2 = 0 then certPow (a*a) f (n/2)
    else certPow (a*a) f (n/2) * a

private theorem certPow_correct {m : ℕ} (a : ZMod m) (f n : ℕ)
    (hn : n < 2^f) : certPow a f n = a^n := by
  induction f generalizing n a with
  | zero =>
    have hn1 : n < 1 := by simpa using hn
    have he : n = 0 := by omega
    subst n
    simp [certPow]
  | succ f ih =>
    have hhalf : n/2 < 2^f := by
      rw [pow_succ] at hn
      omega
    simp only [certPow, ih (a := a*a) (n := n/2) hhalf]
    split
    · rename_i he
      rw [← pow_two, ← pow_mul]
      congr 1 <;> omega
    · rename_i he
      rw [← pow_two, ← pow_mul, ← pow_succ]
      congr 1 <;> omega

private theorem certPow_eq_one {m : ℕ} (a : ZMod m) {f n : ℕ}
    (hn : n < 2^f) (hc : certPow a f n = 1) : a^n = 1 := by
  rwa [certPow_correct a f n hn] at hc

private theorem certPow_ne_one {m : ℕ} (a : ZMod m) {f n : ℕ}
    (hn : n < 2^f) (hc : certPow a f n ≠ 1) : a^n ≠ 1 := by
  rwa [certPow_correct a f n hn] at hc

/-- Lucas certificate for the large prime factor of 2^64+1. -/
theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  apply lucas_primality 67280421310721 (3 : ZMod 67280421310721)
  · exact certPow_eq_one (f := 64) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2^8*5)*47)*373)*2998279 := hd
    have hcases : q = 2 ∨ q = 5 ∨ q = 47 ∨ q = 373 ∨ q = 2998279 := by
      rcases hq.dvd_mul.mp hd' with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · rcases hq.dvd_mul.mp hd with hd | hd
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
                (hq.dvd_of_dvd_pow hd))
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hd))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp hd)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 373)).mp hd))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2998279)).mp hd))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      exact certPow_ne_one (f := 64) _ (by norm_num) (by decide)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
/-- Finite certificate: all possible predecessors of a solution with exact
2-adic valuation seven and dyadic predecessor order are excluded. -/
theorem no_exact_128_of_predecessor_mersenne {k : ℕ} (hk : 1 < k)
    (hmod : k % 256 = 128) (h255 : 255 ∣ k-1)
    (hd : k-1 ∣ 2^128-1) (h : k^4-1 ∣ 2^k-1) : False := by
  obtain ⟨r,hr⟩ := h255
  have hprod : 255*r ∣ 255*((641*257)*(65537*274177)*(6700417*67280421310721)) := by
    rw [← hr]
    exact hd
  have hrd : r ∣ (641*257)*(65537*274177)*(6700417*67280421310721) :=
    (mul_dvd_mul_iff_left (by decide : (255:ℕ) ≠ 0)).mp hprod
  obtain ⟨u,v,hu,hv,huv⟩ := dvd_mul.mp hrd
  obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp hu
  obtain ⟨a,b,ha,hb,hab⟩ := dvd_mul.mp hx
  obtain ⟨c,d,hc,he,hcd⟩ := dvd_mul.mp hy
  obtain ⟨e,f,hf,hg,hef⟩ := dvd_mul.mp hv
  have hkEq : k = 255*((a*b)*(c*d)*(e*f))+1 := by
    rw [huv,hxy,hab,hcd,hef] at hr
    omega
  have hm := pow_two_eq_one_of_dvd h
  clear hr hprod hrd huv hxy hab hcd hef hk hd h
  subst k
  have h641 : Nat.Prime 641 := by norm_num
  have h257 : Nat.Prime 257 := by norm_num
  have h65537 : Nat.Prime 65537 := by norm_num
  have h274177 : Nat.Prime 274177 := by norm_num
  have h6700417 : Nat.Prime 6700417 := by norm_num
  rcases (Nat.dvd_prime h641).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime h257).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime h65537).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime h274177).mp he with rfl | rfl <;>
    rcases (Nat.dvd_prime h6700417).mp hf with rfl | rfl <;>
    rcases (Nat.dvd_prime prime_67280421310721).mp hg with rfl | rfl
  all_goals (try norm_num at hmod)
  all_goals
    exact certPow_ne_one (f := 128) _ (by norm_num) (by decide) hm

/-- This exclusion does not require the odd part of k to be prime. -/
theorem no_exact_128_of_dyadic_order {k t : ℕ} (hk : 1 < k)
    (hmod : k % 256 = 128) (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (h : k^4-1 ∣ 2^k-1) : False := by
  have hdk : (2:ℕ)^t ∣ k := by
    rw [← ht]
    exact orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd (sub_one_dvd_of_divisibility h))
  have ht7 : t ≤ 7 := by
    by_contra hn
    have hh : (2:ℕ)^8 ∣ 2^t := pow_dvd_pow 2 (by omega)
    have hh' : 256 ∣ k := hh.trans hdk
    have := Nat.mod_eq_zero_of_dvd hh'
    omega
  have h32 : 32 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
  exact no_exact_128_of_predecessor_mersenne hk hmod
    (two_fifty_five_dvd_predecessor_of_dyadic_order hk h h32 ht)
    (predecessor_dvd_mersenne_of_dyadic_order (s := 7) ht ht7) h

/-- The odd part cannot be a prime when the dyadic factor is 128. -/
theorem no_128_times_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (128*p)^4-1 ∣ 2^(128*p)-1) : False := by
  have hp55 : 55 < p := prime_odd_part_gt_55 (b := 7) hp hp2 h
  have hk : 1 < 128*p := by omega
  have hlarge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 128*p → 128*p < (2*q)^2 := by
    intro q hq hq2 hqd
    rcases hq.dvd_mul.mp hqd with hd | hd
    · have he : q ∣ (2:ℕ)^7 := hd
      exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow he))).elim
    · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      nlinarith [Nat.mul_le_mul_right p (show 56 ≤ p by omega)]
  obtain ⟨t,ht⟩ := predecessor_order_is_dyadic_of_large_odd_primes hk h hlarge
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2
  have hmod : (128*p)%256 = 128 := by omega
  exact no_exact_128_of_dyadic_order hk hmod ht h

end HaslerPartial

#print axioms HaslerPartial.prime_67280421310721
#print axioms HaslerPartial.no_exact_128_of_predecessor_mersenne
#print axioms HaslerPartial.no_exact_128_of_dyadic_order
#print axioms HaslerPartial.no_128_times_odd_prime

namespace HaslerPartial

/-- Divisors of 2^16-1 give a finite list of possible odd primes. -/
private theorem sixteen_divisor_certificate {d : ℕ} (hd : d ∣ 65535) :
    d+1 ∣ 2^16*3^2*5*11*13*19*23*29*43*113*193*241*331*643 := by
  have hd' : d ∣ (3*5)*(17*257) := hd
  obtain ⟨u,v,hu,hv,rfl⟩ := dvd_mul.mp hd'
  obtain ⟨a,b,ha,hb,rfl⟩ := dvd_mul.mp hu
  obtain ⟨c,e,hc,he,rfl⟩ := dvd_mul.mp hv
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 257)).mp he with rfl | rfl <;>
    decide

/-- All three gcd congruences are periodic after removing p from the modulus. -/
private theorem sixteen_period_filter {p a N t : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hN : ∃ e : ℕ, 65535 = p^e*N) (ht : p^t ≡ 1 [MOD N])
    (h : (16*p^a)^4-1 ∣ 2^(16*p^a)-1) :
    ((16*p^(a%t)-1).gcd N % p = p-1) ∧
    ((16*p^(a%t)+1).gcd N % p = 1) ∧
    (((16*p^(a%t))^2+1).gcd N % p = 1) := by
  let k := 16*p^a
  have hpow := Nat.one_le_pow a p hp.pos
  have hk : 1 < k := by dsimp [k]; omega
  have hpk : p ∣ k := (dvd_pow_self p ha.ne').trans (dvd_mul_left _ _)
  have hc := coprime_sub_one_of_dvd hk.le hp hpk
  have hcplus := eight_coprime_plus hp hpk
  have hcsq := eight_coprime_plus hp (hpk.trans (dvd_pow_self k (by decide : 2 ≠ 0)))
  have hm := gcd_mersenne_mod_prime_pow (n := k-1) (r := 16) (a := a) (b := 0)
    (by omega) (by decide) hp ha hc (sub_one_dvd_of_divisibility h)
  have hs := gcd_mersenne_mod_prime_pow (n := k+1) (r := 16) (a := a) (b := 0)
    (by omega) (by decide) hp ha hcplus (eight_add_one_dvd (by omega) h)
  have hq := gcd_mersenne_mod_prime_pow (n := k^2+1) (r := 16) (a := a) (b := 0)
    (by positivity) (by decide) hp ha hcsq (square_add_one_dvd_of_divisibility h)
  have hconst : 2 ^ (16 * p ^ 0) - 1 = 65535 := by norm_num
  have hmodulus : p ^ (0 + 1) = p := by simp
  rw [hconst, hmodulus] at hm hs hq
  obtain ⟨e,he⟩ := hN
  rw [he, eight_strip (hc.pow_right e)] at hm
  rw [he, eight_strip (hcplus.pow_right e)] at hs
  rw [he, eight_strip (hcsq.pow_right e)] at hq
  have hz : k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
  have hzp : k ≡ p [MOD p] := hz.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm
  have hm' := hm.trans (hzp.sub hk.le hp.one_lt.le Nat.ModEq.rfl)
  have hs' := hs.trans (hz.add_right 1)
  have hq' := hq.trans ((hz.pow 2).add_right 1)
  have hred : k ≡ 16*p^(a%t) [MOD N] := (eight_period_reduce (a := a) ht).mul_left 16
  have hrpos : 1 ≤ 16*p^(a%t) := by
    have := Nat.one_le_pow (a%t) p hp.pos
    omega
  have hgm := (hred.sub hk.le hrpos Nat.ModEq.rfl).gcd_eq
  have hgs := (hred.add_right 1).gcd_eq
  have hgq := ((hred.pow 2).add_right 1).gcd_eq
  rw [hgm] at hm'
  rw [hgs] at hs'
  rw [hgq] at hq'
  have h1 : (p-1)%p = p-1 := Nat.mod_eq_of_lt (by have := hp.one_lt; omega)
  have h2 : 1%p = 1 := Nat.mod_eq_of_lt hp.one_lt
  change (16*p^(a%t)-1).gcd N % p = (p-1)%p at hm'
  change (16*p^(a%t)+1).gcd N % p = 1%p at hs'
  change ((16*p^(a%t))^2+1).gcd N % p = 1%p at hq'
  rw [h1] at hm'
  rw [h2] at hs' hq'
  exact ⟨hm',hs',hq'⟩

private theorem sixteen_prime_candidates {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : (16*p^a)^4-1 ∣ 2^(16*p^a)-1) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 43 ∨ p = 113 ∨ p = 193 ∨ p = 241 ∨ p = 331 ∨ p = 643 := by
  have hpd := prime_dvd_gcd_mersenne_add_one (r := 16) (by decide) hp ha h
  have hd := Nat.gcd_dvd_right (16*p^a-1) 65535
  have hprod := hpd.trans (sixteen_divisor_certificate hd)
  rcases hp.dvd_mul.mp hprod with hprod | hlast
  · rcases hp.dvd_mul.mp hprod with hprod | hlast
    · rcases hp.dvd_mul.mp hprod with hprod | hlast
      · rcases hp.dvd_mul.mp hprod with hprod | hlast
        · rcases hp.dvd_mul.mp hprod with hprod | hlast
          · rcases hp.dvd_mul.mp hprod with hprod | hlast
            · rcases hp.dvd_mul.mp hprod with hprod | hlast
              · rcases hp.dvd_mul.mp hprod with hprod | hlast
                · rcases hp.dvd_mul.mp hprod with hprod | hlast
                  · rcases hp.dvd_mul.mp hprod with hprod | hlast
                    · rcases hp.dvd_mul.mp hprod with hprod | hlast
                      · rcases hp.dvd_mul.mp hprod with hprod | hlast
                        · rcases hp.dvd_mul.mp hprod with hprod | hlast
                          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hprod))
                          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow hlast)))
                        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hlast)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp hlast))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp hlast)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp hlast))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp hlast)))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29)).mp hlast))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp hlast)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 113)).mp hlast))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 193)).mp hlast)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 241)).mp hlast))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 331)).mp hlast)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 643)).mp hlast)))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_3 (i : Fin 256) :
    (((16*3^i.val-1).gcd 21845 % 3 = 2) ∧
     ((16*3^i.val+1).gcd 21845 % 3 = 1) ∧
     (((16*3^i.val)^2+1).gcd 21845 % 3 = 1)) → i.val = 192 := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_5 (i : Fin 256) :
    (((16*5^i.val-1).gcd 13107 % 5 = 4) ∧
     ((16*5^i.val+1).gcd 13107 % 5 = 1) ∧
     (((16*5^i.val)^2+1).gcd 13107 % 5 = 1)) → False := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_11 (i : Fin 64) :
    (((16*11^i.val-1).gcd 65535 % 11 = 10) ∧
     ((16*11^i.val+1).gcd 65535 % 11 = 1) ∧
     (((16*11^i.val)^2+1).gcd 65535 % 11 = 1)) → False := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_13 (i : Fin 128) :
    (((16*13^i.val-1).gcd 65535 % 13 = 12) ∧
     ((16*13^i.val+1).gcd 65535 % 13 = 1) ∧
     (((16*13^i.val)^2+1).gcd 65535 % 13 = 1)) → False := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_19 (i : Fin 256) :
    (((16*19^i.val-1).gcd 65535 % 19 = 18) ∧
     ((16*19^i.val+1).gcd 65535 % 19 = 1) ∧
     (((16*19^i.val)^2+1).gcd 65535 % 19 = 1)) → False := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_23 (i : Fin 64) :
    (((16*23^i.val-1).gcd 65535 % 23 = 22) ∧
     ((16*23^i.val+1).gcd 65535 % 23 = 1) ∧
     (((16*23^i.val)^2+1).gcd 65535 % 23 = 1)) → False := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_29 (i : Fin 128) :
    (((16*29^i.val-1).gcd 65535 % 29 = 28) ∧
     ((16*29^i.val+1).gcd 65535 % 29 = 1) ∧
     (((16*29^i.val)^2+1).gcd 65535 % 29 = 1)) → False := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_43 (i : Fin 256) :
    (((16*43^i.val-1).gcd 65535 % 43 = 42) ∧
     ((16*43^i.val+1).gcd 65535 % 43 = 1) ∧
     (((16*43^i.val)^2+1).gcd 65535 % 43 = 1)) → False := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_113 (i : Fin 128) :
    (((16*113^i.val-1).gcd 65535 % 113 = 112) ∧
     ((16*113^i.val+1).gcd 65535 % 113 = 1) ∧
     (((16*113^i.val)^2+1).gcd 65535 % 113 = 1)) → False := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_193 (i : Fin 16) :
    (((16*193^i.val-1).gcd 65535 % 193 = 192) ∧
     ((16*193^i.val+1).gcd 65535 % 193 = 1) ∧
     (((16*193^i.val)^2+1).gcd 65535 % 193 = 1)) → False := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_241 (i : Fin 16) :
    (((16*241^i.val-1).gcd 65535 % 241 = 240) ∧
     ((16*241^i.val+1).gcd 65535 % 241 = 1) ∧
     (((16*241^i.val)^2+1).gcd 65535 % 241 = 1)) → i.val % 4 = 1 := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_331 (i : Fin 256) :
    (((16*331^i.val-1).gcd 65535 % 331 = 330) ∧
     ((16*331^i.val+1).gcd 65535 % 331 = 1) ∧
     (((16*331^i.val)^2+1).gcd 65535 % 331 = 1)) → False := by
  revert i
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sixteen_cert_643 (i : Fin 16) :
    (((16*643^i.val-1).gcd 65535 % 643 = 642) ∧
     ((16*643^i.val+1).gcd 65535 % 643 = 1) ∧
     (((16*643^i.val)^2+1).gcd 65535 % 643 = 1)) → False := by
  revert i
  decide

/-- For k = 16*p^a the only possible prime bases and exponent classes. -/
theorem sixteen_prime_power_restriction {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (h : (16*p^a)^4-1 ∣ 2^(16*p^a)-1) :
    (p = 3 ∧ a%256 = 192) ∨ (p = 241 ∧ a%4 = 1) := by
  rcases sixteen_prime_candidates hp ha h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hp2 rfl).elim
  · have hf := sixteen_period_filter (N := 21845) (t := 256) hp ha
      ⟨1, by decide⟩ (by decide) h
    have hc := sixteen_cert_3 ⟨a%256, Nat.mod_lt _ (by decide)⟩ hf
    exact Or.inl ⟨rfl,hc⟩
  · have hf := sixteen_period_filter (N := 13107) (t := 256) hp ha
      ⟨1, by decide⟩ (by decide) h
    have hc := sixteen_cert_5 ⟨a%256, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim
  · have hf := sixteen_period_filter (N := 65535) (t := 64) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_11 ⟨a%64, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim
  · have hf := sixteen_period_filter (N := 65535) (t := 128) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_13 ⟨a%128, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim
  · have hf := sixteen_period_filter (N := 65535) (t := 256) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_19 ⟨a%256, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim
  · have hf := sixteen_period_filter (N := 65535) (t := 64) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_23 ⟨a%64, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim
  · have hf := sixteen_period_filter (N := 65535) (t := 128) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_29 ⟨a%128, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim
  · have hf := sixteen_period_filter (N := 65535) (t := 256) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_43 ⟨a%256, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim
  · have hf := sixteen_period_filter (N := 65535) (t := 128) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_113 ⟨a%128, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim
  · have hf := sixteen_period_filter (N := 65535) (t := 16) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_193 ⟨a%16, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim
  · have hf := sixteen_period_filter (N := 65535) (t := 16) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_241 ⟨a%16, Nat.mod_lt _ (by decide)⟩ hf
    exact Or.inr ⟨rfl,by change (a%16)%4 = 1 at hc; omega⟩
  · have hf := sixteen_period_filter (N := 65535) (t := 256) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_331 ⟨a%256, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim
  · have hf := sixteen_period_filter (N := 65535) (t := 16) hp ha
      ⟨0, by decide⟩ (by decide) h
    have hc := sixteen_cert_643 ⟨a%16, Nat.mod_lt _ (by decide)⟩ hf
    exact hc.elim

end HaslerPartial

#print axioms HaslerPartial.sixteen_prime_power_restriction

namespace HaslerPartial

/-- A square-root factor rules out the last candidate with prime base 3. -/
theorem no_sixteen_times_three_pow {a : ℕ} (ha : 0 < a)
    (h : (16*3^a)^4-1 ∣ 2^(16*3^a)-1) : False := by
  rcases sixteen_prime_power_restriction Nat.prime_three (by decide) ha h with hh | hh
  · have hares := hh.2
    let b := a/2
    let x := 4*3^b
    have hab : a = b*2 := by dsimp [b]; omega
    have hb : 0 < b := by dsimp [b]; omega
    have hxp : 1 < x := by
      dsimp [x]
      have := Nat.one_le_pow b 3 (by decide)
      omega
    have hx3 : 3 ∣ x := (dvd_pow_self 3 hb.ne').trans (dvd_mul_left _ _)
    have hksq : 16*3^a = x^2 := by
      conv_lhs => rw [hab, pow_mul]
      dsimp [x]
      ring
    have hdiv : x-1 ∣ 16*3^a-1 := by
      rw [hksq]
      exact Nat.sub_one_dvd_pow_sub_one x 2
    have hc := coprime_sub_one_of_dvd hxp.le Nat.prime_three hx3
    have hg := gcd_mersenne_mod_prime_pow (n := x-1) (r := 16) (p := 3)
      (a := a) (b := 0) (by omega) (by decide) Nat.prime_three ha hc
      (hdiv.trans (sub_one_dvd_of_divisibility h))
    have hconst : 2^(16*3^0)-1 = (65535:ℕ) := by decide
    have hmodulus : (3:ℕ)^(0+1) = 3 := by decide
    rw [hconst, hmodulus, show (65535:ℕ) = 3*21845 by decide, eight_strip hc] at hg
    have hred : x ≡ 4*3^(b%256) [MOD 21845] :=
      (eight_period_reduce (a := b) (by decide : (3:ℕ)^256 ≡ 1 [MOD 21845])).mul_left 4
    have hrpos : 1 ≤ 4*3^(b%256) := by
      have := Nat.one_le_pow (b%256) 3 (by decide)
      omega
    have hgg := (hred.sub hxp.le hrpos Nat.ModEq.rfl).gcd_eq
    have hbmod : b%256 = 96 ∨ b%256 = 224 := by omega
    have hgcd : (x-1).gcd 21845 = 1 := by
      rcases hbmod with hh | hh
      · rw [hh] at hgg
        exact hgg.trans (by decide)
      · rw [hh] at hgg
        exact hgg.trans (by decide)
    rw [hgcd] at hg
    have hxmod : x ≡ 3 [MOD 3] :=
      (Nat.modEq_zero_iff_dvd.mpr hx3).trans (by decide : 0 ≡ 3 [MOD 3])
    have hbad : 1 ≡ 2 [MOD 3] := hg.trans (hxmod.sub hxp.le (by decide) Nat.ModEq.rfl)
    exact (by decide : ¬ (1 ≡ 2 [MOD 3])) hbad
  · omega

/-- The remaining prime base 241 must have an exponent congruent to 9 modulo 12. -/
theorem sixteen_241_exponent_restriction {a : ℕ} (ha : 0 < a)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) : a%12 = 9 := by
  let k := 16*241^a
  have hk : 1 < k := by
    dsimp [k]
    have := Nat.one_le_pow a 241 (by decide)
    omega
  have ha4 : a%4 = 1 := by
    rcases sixteen_prime_power_restriction (by decide : Nat.Prime 241) (by decide) ha h with hh | hh
    · omega
    · exact hh.2
  have hk3 : k ≡ 1 [MOD 3] := by
    have hp : (241:ℕ) ≡ 1 [MOD 3] := by decide
    simpa [k] using (by decide : (16:ℕ) ≡ 1 [MOD 3]).mul (hp.pow a)
  have ha3 : a%3 = 0 := by
    by_contra hn
    have hh : a%3 = 1 ∨ a%3 = 2 := by omega
    rcases hh with h1 | h2
    · have h6 : a%6 = 1 := by omega
      have hr : k ≡ 16*241^(a%6) [MOD 7] :=
        (eight_period_reduce (a := a) (by decide : (241:ℕ)^6 ≡ 1 [MOD 7])).mul_left 16
      rw [h6] at hr
      have hk4 : k^4 ≡ 1 [MOD 7] := (hr.pow 4).trans (by decide)
      have hd : 7 ∣ k^4-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow 4 k (by omega))).mp hk4.symm
      have hm : 1 ≡ 2^k [MOD 7] :=
        Nat.modEq_of_dvd' (Nat.one_le_pow k 2 (by decide)) (hd.trans h)
      have hkr : k%3 = 1 := by exact hk3
      have hpr := eight_period_reduce (a := k) (by decide : (2:ℕ)^3 ≡ 1 [MOD 7])
      rw [hkr] at hpr
      exact (by decide : ¬ ((1:ℕ) ≡ 2^1 [MOD 7])) (hm.trans hpr)
    · have hr : k ≡ 16*241^(a%3) [MOD 9] :=
        (eight_period_reduce (a := a) (by decide : (241:ℕ)^3 ≡ 1 [MOD 9])).mul_left 16
      rw [h2] at hr
      have hk4 : k^4 ≡ 1 [MOD 9] := (hr.pow 4).trans (by decide)
      have hd : 9 ∣ k^4-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow 4 k (by omega))).mp hk4.symm
      exact (hasler_small_square_exclusions hk h).1 hd
  omega

/-- Combined refinement of the fixed two-adic part 16. -/
theorem sixteen_prime_power_refined {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (h : (16*p^a)^4-1 ∣ 2^(16*p^a)-1) : p = 241 ∧ a%12 = 9 := by
  rcases sixteen_prime_power_restriction hp hp2 ha h with hh | hh
  · obtain ⟨rfl, _⟩ := hh
    exact (no_sixteen_times_three_pow ha h).elim
  · obtain ⟨rfl, _⟩ := hh
    exact ⟨rfl, sixteen_241_exponent_restriction ha h⟩

end HaslerPartial

#print axioms HaslerPartial.no_sixteen_times_three_pow
#print axioms HaslerPartial.sixteen_241_exponent_restriction
#print axioms HaslerPartial.sixteen_prime_power_refined

namespace HaslerPartial

/-- A periodic obstruction for a fixed factor r and arbitrary exponent a.
    Prime powers q^j can be used as certificates, not merely primes q. -/
theorem fixed_prime_power_residue_obstruction {r p a q j t i : ℕ}
    (hk : 1 < r*p^a) (hq : q.Prime) (hj : 0 < j)
    (hc : (q-1).Coprime p) (ht : p^t ≡ 1 [MOD q^j])
    (hi : a%t = i) (hroot : (r*p^i)^4 ≡ 1 [MOD q^j])
    (hbad : ¬ q^j ∣ 2^(r.gcd (q-1))-1)
    (h : (r*p^a)^4-1 ∣ 2^(r*p^a)-1) : False := by
  have hr : r*p^a ≡ r*p^(a%t) [MOD q^j] :=
    (eight_period_reduce (a := a) ht).mul_left r
  rw [hi] at hr
  have hk4 : (r*p^a)^4 ≡ 1 [MOD q^j] := (hr.pow 4).trans hroot
  have hd : q^j ∣ (r*p^a)^4-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow 4 (r*p^a) (by omega))).mp hk4.symm
  have hs := hasler_prime_power_gcd_exponent hk hq hj hd h
  have hg : (r*p^a).gcd (q-1) = r.gcd (q-1) := by
    calc
      (r*p^a).gcd (q-1) = (q-1).gcd (p^a*r) := by
        rw [Nat.gcd_comm (r*p^a) (q-1), mul_comm r (p^a)]
      _ = (q-1).gcd r := eight_strip (hc.pow_right a)
      _ = r.gcd (q-1) := Nat.gcd_comm _ _
  rw [hg] at hs
  exact hbad hs

/-- Seven further periodic obstructions for the remaining prime base 241. -/
theorem sixteen_241_sieve {a : ℕ} (ha : 0 < a)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) :
    a%60 ≠ 33 ∧ a%84 ≠ 57 ∧ a%84 ≠ 69 ∧ a%252 ≠ 9 ∧
    a%132 ≠ 81 ∧ a%276 ≠ 9 ∧ a%348 ≠ 9 := by
  have hk : 1 < 16*241^a := by
    have := Nat.one_le_pow a 241 (by decide)
    omega
  have h31 : a%60 ≠ 33 := by
    intro hh
    have hi : a%30 = 3 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 31) (j := 1) (t := 30) (i := 3) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h29 : a%84 ≠ 57 := by
    intro hh
    have hi : a%14 = 1 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 29) (j := 1) (t := 14) (i := 1) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h43 : a%84 ≠ 69 := by
    intro hh
    have hi : a%42 = 27 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 43) (j := 1) (t := 42) (i := 27) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h127 : a%252 ≠ 9 := by
    intro hh
    have hi : a%126 = 9 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 127) (j := 1) (t := 126) (i := 9) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h23 : a%132 ≠ 81 := by
    intro hh
    have hi : a%22 = 15 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 23) (j := 1) (t := 22) (i := 15) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h47 : a%276 ≠ 9 := by
    intro hh
    have hi : a%23 = 9 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 47) (j := 1) (t := 23) (i := 9) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h59 : a%348 ≠ 9 := by
    intro hh
    have hi : a%29 = 9 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 59) (j := 1) (t := 29) (i := 9) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  exact ⟨h31,h29,h43,h127,h23,h47,h59⟩

/-- Combine the proven two-candidate reduction with the new residue sieve. -/
theorem sixteen_prime_power_sieved {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (h : (16*p^a)^4-1 ∣ 2^(16*p^a)-1) :
    p = 241 ∧ a%12 = 9 ∧ a%60 ≠ 33 ∧ a%84 ≠ 57 ∧ a%84 ≠ 69 ∧
    a%252 ≠ 9 ∧ a%132 ≠ 81 ∧ a%276 ≠ 9 ∧ a%348 ≠ 9 := by
  obtain ⟨rfl, ha12⟩ := sixteen_prime_power_refined hp hp2 ha h
  exact ⟨rfl, ha12, sixteen_241_sieve ha h⟩

end HaslerPartial

#print axioms HaslerPartial.fixed_prime_power_residue_obstruction
#print axioms HaslerPartial.sixteen_241_sieve
#print axioms HaslerPartial.sixteen_prime_power_sieved

namespace HaslerPartial

/-- Further periodic obstructions, including a prime-square obstruction modulo 25. -/
theorem sixteen_241_sieve_extended {a : ℕ} (ha : 0 < a)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) :
    a%60 ≠ 9 ∧
    a%108 ≠ 57 ∧
    a%156 ≠ 57 ∧
    a%156 ≠ 93 ∧
    a%228 ≠ 105 ∧
    a%276 ≠ 57 ∧
    a%348 ≠ 105 := by
  have hk : 1 < 16*241^a := by
    have := Nat.one_le_pow a 241 (by decide)
    omega
  have h0 : a%60 ≠ 9 := by
    intro hh
    have hi : a%5 = 4 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 5) (j := 2) (t := 5) (i := 4) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h1 : a%108 ≠ 57 := by
    intro hh
    have hi : a%108 = 57 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 433) (j := 1) (t := 108) (i := 57) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h2 : a%156 ≠ 57 := by
    intro hh
    have hi : a%26 = 5 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 53) (j := 1) (t := 26) (i := 5) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h3 : a%156 ≠ 93 := by
    intro hh
    have hi : a%156 = 93 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 157) (j := 1) (t := 156) (i := 93) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h4 : a%228 ≠ 105 := by
    intro hh
    have hi : a%19 = 10 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 457) (j := 1) (t := 19) (i := 10) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h5 : a%276 ≠ 57 := by
    intro hh
    have hi : a%69 = 57 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 277) (j := 1) (t := 69) (i := 57) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  have h6 : a%348 ≠ 105 := by
    intro hh
    have hi : a%29 = 18 := by omega
    exact fixed_prime_power_residue_obstruction (r := 16) (p := 241)
      (q := 233) (j := 1) (t := 29) (i := 18) hk
      (by decide) (by decide) (by decide) (by decide) hi (by decide) (by decide) h
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

/-- The prime-square certificate reduces the exponent modulo 60 to three residues. -/
theorem sixteen_241_three_residues_mod60 {a : ℕ} (ha : 0 < a)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) :
    a%60 = 21 ∨ a%60 = 45 ∨ a%60 = 57 := by
  have h12 := sixteen_241_exponent_restriction ha h
  have h33 := (sixteen_241_sieve ha h).1
  have h9 := (sixteen_241_sieve_extended ha h).1
  omega

end HaslerPartial

#print axioms HaslerPartial.sixteen_241_sieve_extended
#print axioms HaslerPartial.sixteen_241_three_residues_mod60

namespace HaslerPartial

/-- Every divisor coprime to the smaller Mersenne number lies in the
    progression 1 modulo the next prime power. -/
theorem coprime_mersenne_divisor_congruence {n r p a b : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hp : p.Prime) (hb : b < a)
    (hcp : n.Coprime p) (hcM : n.Coprime (2^(r*p^b)-1))
    (h : n ∣ 2^(r*p^a)-1) : n ≡ 1 [MOD p^(b+1)] := by
  have hg := gcd_mersenne_mod_prime_pow hn hr hp hb hcp h
  change n.gcd (2^(r*p^b)-1) = 1 at hcM
  rw [hcM] at hg
  exact hg.symm

/-- Exact small-period gcds for the remaining base 241. -/
theorem sixteen_241_exact_gcds {a : ℕ} (ha : 0 < a)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) :
    (16*241^a-1).gcd 65535 = 3855 ∧
    (16*241^a+1).gcd 65535 = 1 ∧
    ((16*241^a)^2+1).gcd 65535 = 1 := by
  have ha12 := sixteen_241_exponent_restriction ha h
  have hr : 16*241^a ≡ 16*241^(a%16) [MOD 65535] :=
    (eight_period_reduce (a := a) (by decide : (241:ℕ)^16 ≡ 1 [MOD 65535])).mul_left 16
  have hp := Nat.one_le_pow a 241 (by decide)
  have hp' := Nat.one_le_pow (a%16) 241 (by decide)
  have hm := (hr.sub (by omega : 1 ≤ 16*241^a)
    (by omega : 1 ≤ 16*241^(a%16)) Nat.ModEq.rfl).gcd_eq
  have hs := (hr.add_right 1).gcd_eq
  have hsq := ((hr.pow 2).add_right 1).gcd_eq
  have hc : a%16 = 1 ∨ a%16 = 5 ∨ a%16 = 9 ∨ a%16 = 13 := by omega
  rcases hc with hi | hi | hi | hi <;> rw [hi] at hm hs hsq <;>
    exact ⟨hm.trans (by decide), hs.trans (by decide), hsq.trans (by decide)⟩

/-- All positive divisors of either successor are 1 modulo 241. -/
theorem sixteen_241_successor_divisors {a d : ℕ} (ha : 0 < a)
    (hd : d ∣ 16*241^a+1 ∨ d ∣ (16*241^a)^2+1)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) : d ≡ 1 [MOD 241] := by
  let k := 16*241^a
  have hk : 1 < k := by
    dsimp [k]
    have := Nat.one_le_pow a 241 (by decide)
    omega
  have hp : Nat.Prime 241 := by decide
  have hpk : 241 ∣ k := (dvd_pow_self 241 ha.ne').trans (dvd_mul_left _ _)
  have hg := sixteen_241_exact_gcds ha h
  have hconst : 2^(16*(241:ℕ)^0)-1 = 65535 := by decide
  have hmod : (241:ℕ)^(0+1) = 241 := by decide
  have aux {n : ℕ} (hn : 0 < n) (hdn : d ∣ n) (hc : n.Coprime 241)
      (hcM : n.Coprime 65535) (hN : n ∣ 2^k-1) : d ≡ 1 [MOD 241] := by
    have hd0 : d ≠ 0 := by
      intro he
      rw [he] at hdn
      simp at hdn
      omega
    have hcM' : d.Coprime (2^(16*(241:ℕ)^0)-1) := by
      rw [hconst]
      exact hcM.coprime_dvd_left hdn
    have hh := coprime_mersenne_divisor_congruence (r := 16) (a := a) (b := 0)
      hd0 (by decide) hp ha (hc.coprime_dvd_left hdn) hcM' (hdn.trans hN)
    rw [hmod] at hh
    exact hh
  rcases hd with hd | hd
  · exact aux (n := k+1) (by omega) hd (eight_coprime_plus hp hpk)
      hg.2.1 (eight_add_one_dvd (by omega) h)
  · exact aux (n := k^2+1) (by positivity) hd
      (eight_coprime_plus hp (hpk.trans (dvd_pow_self k (by decide : 2 ≠ 0))))
      hg.2.2 (square_add_one_dvd_of_divisibility h)

/-- Reciprocity makes the remaining candidate k a square at every prime
    factor of either successor. -/
theorem sixteen_241_square_at_successor_prime {a q : ℕ} (ha : 0 < a)
    (hq : q.Prime) (hd : q ∣ 16*241^a+1 ∨ q ∣ (16*241^a)^2+1)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) :
    IsSquare ((16*241^a : ℕ) : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  have hqr := sixteen_241_successor_divisors ha hd h
  change q%241 = 1 at hqr
  have hq2 : q ≠ 2 := by omega
  have hmod : (q:ℤ) % 241 = (1:ℤ) % 241 := by
    obtain ⟨t,ht⟩ : 241 ∣ q-1 := by omega
    have he : q = 241*t+1 := by have := hq.two_le; omega
    rw [he]
    push_cast
    simp [Int.add_emod, Int.mul_emod]
  have hj : jacobiSym 241 q = 1 := by
    calc
      jacobiSym 241 q = jacobiSym (q:ℤ) 241 :=
        jacobiSym.quadratic_reciprocity_one_mod_four (by decide : (241:ℕ)%4 = 1)
          (hq.odd_of_ne_two hq2)
      _ = jacobiSym 1 241 := jacobiSym.mod_left' hmod
      _ = 1 := jacobiSym.one_left 241
  have hs : IsSquare (241 : ZMod q) := by
    simpa only [Int.cast_ofNat] using (ZMod.isSquare_of_jacobiSym_eq_one hj)
  obtain ⟨x,hx⟩ := hs
  refine ⟨4*x^a, ?_⟩
  push_cast
  rw [hx, mul_pow]
  ring

/-- An element whose 2^t-th power equals -1 has order exactly 2^(t+1). -/
private theorem two_power_order_from_neg_one {q t : ℕ} (hq : q.Prime)
    (hq2 : 2 < q) {x : ZMod q} (hx : x^(2^t) = -1) : 2^(t+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨hq2⟩
  have hne : x ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity : (2:ℕ)^t ≠ 0)] at hx
    exact (neg_ne_zero.mpr one_ne_zero) hx.symm
  have hz : x^(2^(t+1)) = 1 := by rw [pow_succ, pow_mul, hx]; norm_num
  have hd := orderOf_dvd_of_pow_eq_one hz
  have hnot : ¬ orderOf x ∣ 2^t := by
    intro he
    have hh := orderOf_dvd_iff_pow_eq_one.mp he
    rw [hx] at hh
    exact ZMod.neg_one_ne_one hh
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hie : i = t+1 := by
    by_contra hh
    apply hnot
    rw [he]
    exact pow_dvd_pow 2 (by omega : i ≤ t)
  have ho : orderOf x = 2^(t+1) := by rw [he,hie]
  simpa only [ho] using (ZMod.orderOf_dvd_card_sub_one hne)

/-- Prime factors of the linear successor are 1 modulo 964. -/
theorem sixteen_241_linear_prime_progression {a q : ℕ} (ha : 0 < a)
    (hq : q.Prime) (hd : q ∣ 16*241^a+1)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) : 964 ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hr := sixteen_241_successor_divisors ha (Or.inl hd) h
  change q%241 = 1 at hr
  have hq2 : 2 < q := by have := hq.two_le; omega
  have h241 : 241 ∣ q-1 := by omega
  obtain ⟨x,hx⟩ := sixteen_241_square_at_successor_prime ha hq (Or.inl hd) h
  have hz := (ZMod.natCast_eq_zero_iff (16*241^a+1) q).mpr hd
  rw [Nat.cast_add, Nat.cast_one, hx] at hz
  have hx2 : x^(2^1) = -1 := by
    change x^2 = -1
    linear_combination hz
  have h4 : 4 ∣ q-1 := two_power_order_from_neg_one hq hq2 hx2
  exact (by decide : (4:ℕ).Coprime 241).mul_dvd_of_dvd_of_dvd h4 h241

/-- Prime factors of the quadratic successor are 1 modulo 1928. -/
theorem sixteen_241_quadratic_prime_progression {a q : ℕ} (ha : 0 < a)
    (hq : q.Prime) (hd : q ∣ (16*241^a)^2+1)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) : 1928 ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hr := sixteen_241_successor_divisors ha (Or.inr hd) h
  change q%241 = 1 at hr
  have hq2 : 2 < q := by have := hq.two_le; omega
  have h241 : 241 ∣ q-1 := by omega
  obtain ⟨x,hx⟩ := sixteen_241_square_at_successor_prime ha hq (Or.inr hd) h
  have hz := (ZMod.natCast_eq_zero_iff ((16*241^a)^2+1) q).mpr hd
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hx] at hz
  have hx4 : x^(2^2) = -1 := by
    change x^4 = -1
    linear_combination hz
  have h8 : 8 ∣ q-1 := two_power_order_from_neg_one hq hq2 hx4
  exact (by decide : (8:ℕ).Coprime 241).mul_dvd_of_dvd_of_dvd h8 h241

end HaslerPartial

#print axioms HaslerPartial.coprime_mersenne_divisor_congruence
#print axioms HaslerPartial.sixteen_241_exact_gcds
#print axioms HaslerPartial.sixteen_241_successor_divisors
#print axioms HaslerPartial.sixteen_241_square_at_successor_prime
#print axioms HaslerPartial.sixteen_241_linear_prime_progression
#print axioms HaslerPartial.sixteen_241_quadratic_prime_progression

namespace HaslerPartial

/-- If the initial gcd has the wrong residue modulo p^2, a new prime
    must appear in the very next Mersenne step.  It cannot be 1 mod p^2. -/
theorem mersenne_first_step_prime_witness {n r p a : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hp : p.Prime) (ha : 1 < a)
    (hcp : n.Coprime p) (h : n ∣ 2^(r*p^a)-1)
    (hbad : ¬ n.gcd (2^r-1) ≡ n [MOD p^2]) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 2^(r*p)-1 ∧
      ¬ q ∣ 2^r-1 ∧ ¬ q ≡ 1 [MOD p^2] := by
  let A : ℕ := 2^r-1
  let S : ℕ := ∑ i ∈ Finset.range p, ((2 : ℕ)^r)^i
  let G := n.gcd A
  let H := n.gcd (2^(r*p)-1)
  have hfact : S*A = 2^(r*p)-1 := by
    rw [pow_mul]
    exact geom_sum_mul_of_one_le (Nat.one_le_pow r 2 (by decide)) p
  have hGn : G ∣ n := Nat.gcd_dvd_left _ _
  have hGA : G ∣ A := Nat.gcd_dvd_right _ _
  have hHn : H ∣ n := Nat.gcd_dvd_left _ _
  have hHM : H ∣ 2^(r*p)-1 := Nat.gcd_dvd_right _ _
  have hGH : G ∣ H := Nat.dvd_gcd hGn
    (hGA.trans (hfact ▸ dvd_mul_left A S))
  obtain ⟨c,hc⟩ := hGH
  have hG0 : G ≠ 0 := by
    intro he
    rw [he] at hGn
    simp at hGn
    exact hn hGn
  have hc0 : c ≠ 0 := by
    intro he
    rw [hc, he, mul_zero] at hHn
    simp at hHn
    exact hn hHn
  have hHg : H.gcd A ∣ G := Nat.dvd_gcd
    ((Nat.gcd_dvd_left H A).trans hHn) (Nat.gcd_dvd_right H A)
  have hHS : H ∣ S*G :=
    (dvd_mul_gcd_of_dvd_mul (hfact.symm ▸ hHM)).trans
      (Nat.mul_dvd_mul (dvd_refl S) hHg)
  have hcS : c ∣ S := by
    rw [hc, mul_comm S G, mul_dvd_mul_iff_left hG0] at hHS
    exact hHS
  have hHmod : H ≡ n [MOD p^2] := by
    simpa only [H, pow_one] using
      (gcd_mersenne_mod_prime_pow (b := 1) hn hr hp ha hcp h)
  by_contra hno
  have hcmod : c ≡ 1 [MOD p^2] := by
    apply modEq_one_of_prime_divisors hc0
    intro q hq hqc
    have hqH : q ∣ H := hqc.trans ⟨G, by simpa only [mul_comm] using hc⟩
    have hqn := hqH.trans hHn
    have hqM := hqH.trans hHM
    have hqA : ¬ q ∣ A := by
      intro hd
      let : Fact q.Prime := ⟨hq⟩
      have hz := pow_two_eq_one_of_dvd hd
      have hs : q ∣ S := hqc.trans hcS
      have hqp : q ∣ p := by
        apply (ZMod.natCast_eq_zero_iff p q).mp
        simpa [S, hz] using (ZMod.natCast_eq_zero_iff S q).mpr hs
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqn,hqp⟩) hcp
    by_contra hqbad
    exact hno ⟨q,hq,hqn,hqM,hqA,hqbad⟩
  have hHG : H ≡ G [MOD p^2] := by
    rw [hc]
    simpa using hcmod.mul_left G
  exact hbad (hHG.symm.trans hHmod)

/-- The remaining base-241 family requires a predecessor prime from
    2^3856-1 which is absent from 2^16-1 and is not 1 mod 241^2. -/
theorem sixteen_241_first_step_witness {a : ℕ} (ha : 0 < a)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 16*241^a-1 ∧ q ∣ 2^3856-1 ∧
      ¬ q ∣ 65535 ∧ ¬ q ≡ 1 [MOD 58081] := by
  let k := 16*241^a
  have hk : 1 < k := by
    dsimp [k]
    have := Nat.one_le_pow a 241 (by decide)
    omega
  have ha' : 1 < a := by
    have := sixteen_241_exponent_restriction ha h
    omega
  have hp : Nat.Prime 241 := by decide
  have hpk : 241 ∣ k := (dvd_pow_self 241 ha.ne').trans (dvd_mul_left _ _)
  have hp2k : (241:ℕ)^2 ∣ k :=
    (pow_dvd_pow 241 (by omega : 2 ≤ a)).trans (dvd_mul_left _ _)
  have hbad : ¬ (k-1).gcd (2^16-1) ≡ k-1 [MOD (241:ℕ)^2] := by
    intro hm
    have hg : (k-1).gcd (2^16-1) = 3855 :=
      (sixteen_241_exact_gcds ha h).1
    rw [hg] at hm
    have hz : k ≡ (241:ℕ)^2 [MOD (241:ℕ)^2] :=
      (Nat.modEq_zero_iff_dvd.mpr hp2k).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl ((241:ℕ)^2))).symm
    have hb : 3855 ≡ (241:ℕ)^2-1 [MOD (241:ℕ)^2] :=
      hm.trans (hz.sub hk.le (by decide) Nat.ModEq.rfl)
    exact (by decide : ¬ (3855 ≡ (241:ℕ)^2-1 [MOD (241:ℕ)^2])) hb
  exact mersenne_first_step_prime_witness (n := k-1) (r := 16) (p := 241)
    (a := a) (by omega) (by decide) hp ha'
    (coprime_sub_one_of_dvd hk.le hp hpk) (sub_one_dvd_of_divisibility h) hbad

end HaslerPartial

#print axioms HaslerPartial.mersenne_first_step_prime_witness
#print axioms HaslerPartial.sixteen_241_first_step_witness

namespace HaslerPartial

/-- A first-step prime of exact p-adic valuation one in q-1 prevents
    the exponent a from being divisible by p, provided p does not divide s. -/
theorem first_step_predecessor_exponent_obstruction {p q s a : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : ¬ p ∣ s)
    (hpred : q ∣ 2^s*p^a-1)
    (hbig : q ∣ 2^(2^s*p)-1)
    (hsmall : ¬ q ∣ 2^(2^s)-1)
    (hmod : ¬ q ≡ 1 [MOD p^2]) : ¬ p ∣ a := by
  let : Fact q.Prime := ⟨hq⟩
  let t := orderOf (2 : ZMod q)
  have hz := pow_two_eq_one_of_dvd hbig
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro he
    rw [he, zero_pow (by exact Nat.ne_of_gt (Nat.mul_pos (by positivity) hp.pos) : 2^s*p ≠ 0)] at hz
    exact zero_ne_one hz
  have htd : t ∣ 2^s*p := orderOf_dvd_of_pow_eq_one hz
  have htq : t ∣ q-1 := ZMod.orderOf_dvd_card_sub_one htwo
  have htn : ¬ t ∣ 2^s := by
    intro hd
    apply hsmall
    have he : (2 : ZMod q)^(2^s) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow (2^s) 2 (by decide))).mp
    apply (ZMod.natCast_eq_natCast_iff 1 (2^(2^s)) q).mp
    simpa using he.symm
  obtain ⟨u,v,hu,hv,ht⟩ := dvd_mul.mp htd
  have hpt : p ∣ t := by
    rcases (Nat.dvd_prime hp).mp hv with hv | hv
    · exfalso
      apply htn
      simpa [ht,hv] using hu
    · rw [ht,hv]
      exact dvd_mul_left _ _
  obtain ⟨m,hm⟩ := hpt.trans htq
  have hpm : ¬ p ∣ m := by
    intro hd
    apply hmod
    have hd' : p^2 ∣ q-1 := by
      rw [hm,pow_two]
      exact Nat.mul_dvd_mul (dvd_refl p) hd
    exact (Nat.modEq_of_dvd' hq.one_lt.le hd').symm
  have hk : 1 ≤ 2^s*p^a := Nat.mul_pos (by positivity) (pow_pos hp.pos _)
  have hbase : (2 : ZMod q)^s * (p : ZMod q)^a = 1 := by
    have hc := (ZMod.natCast_eq_natCast_iff 1 (2^s*p^a) q).mpr
      (Nat.modEq_of_dvd' hk hpred)
    simpa using hc.symm
  rintro ⟨b,hb⟩
  rw [hb, mul_comm p b, pow_mul] at hbase
  let x := (p : ZMod q)^b
  change (2 : ZMod q)^s * x^p = 1 at hbase
  have hx0 : x ≠ 0 := by
    intro he
    rw [he, zero_pow hp.ne_zero, mul_zero] at hbase
    exact zero_ne_one hbase
  have hxm : (x^p)^m = 1 := by
    rw [← pow_mul, ← hm]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have he : (2 : ZMod q)^(s*m) = 1 := by
    have hh := congrArg (fun z : ZMod q => z^m) hbase
    change ((2 : ZMod q)^s * x^p)^m = (1 : ZMod q)^m at hh
    rw [mul_pow, ← pow_mul, hxm, mul_one, one_pow] at hh
    exact hh
  exact (hp.dvd_mul.mp (hpt.trans (orderOf_dvd_of_pow_eq_one he))).elim hs hpm

/-- General congruence forced by a p-divisible exponent in a power-of-two
    times prime-power candidate, when p does not divide the dyadic exponent. -/
theorem predecessor_first_step_congruence_of_exponent_dvd {p s a : ℕ}
    (hp : p.Prime) (hs : ¬ p ∣ s) (ha : 1 < a) (hpa : p ∣ a)
    (hk : 1 < 2^s*p^a)
    (h : (2^s*p^a)^4-1 ∣ 2^(2^s*p^a)-1) :
    (2^s*p^a-1).gcd (2^(2^s)-1) ≡ 2^s*p^a-1 [MOD p^2] := by
  by_contra hbad
  have hpk : p ∣ 2^s*p^a := (dvd_pow_self p (by omega : a ≠ 0)).trans
    (dvd_mul_left _ _)
  obtain ⟨q,hq,hpred,hbig,hsmall,hmod⟩ :=
    mersenne_first_step_prime_witness (n := 2^s*p^a-1) (r := 2^s)
      (p := p) (a := a) (by omega) (by positivity) hp ha
      (coprime_sub_one_of_dvd hk.le hp hpk) (sub_one_dvd_of_divisibility h) hbad
  exact (first_step_predecessor_exponent_obstruction hp hq hs hpred hbig hsmall hmod) hpa

/-- The remaining base-241 family cannot have an exponent divisible by 241. -/
theorem sixteen_241_exponent_not_dvd_241 {a : ℕ} (ha : 0 < a)
    (h : (16*241^a)^4-1 ∣ 2^(16*241^a)-1) : ¬ 241 ∣ a := by
  obtain ⟨q,hq,hpred,hbig,hsmall,hmod⟩ := sixteen_241_first_step_witness ha h
  have h16 : (2:ℕ)^4 = 16 := by decide
  have h3856 : (16:ℕ)*241 = 3856 := by decide
  have h65535 : (2:ℕ)^16-1 = 65535 := by decide
  have h58081 : (241:ℕ)^2 = 58081 := by decide
  apply first_step_predecessor_exponent_obstruction (p := 241) (s := 4)
    (q := q) (a := a) (by decide) hq (by decide)
  · simpa only [h16] using hpred
  · simpa only [h16,h3856] using hbig
  · simpa only [h16,h65535] using hsmall
  · simpa only [h58081] using hmod

end HaslerPartial

#print axioms HaslerPartial.first_step_predecessor_exponent_obstruction
#print axioms HaslerPartial.predecessor_first_step_congruence_of_exponent_dvd
#print axioms HaslerPartial.sixteen_241_exponent_not_dvd_241

namespace HaslerPartial

/-- The p-part of q-1 must absorb both the p-part of the order of 2
    and the p-part of the exponent a, for q dividing k^4-1. -/
theorem exponent_order_prime_power_amplification {p q s a e c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : ¬ p ∣ 4*s)
    (hk : 1 < 2^s*p^a) (he : 0 < e) (hca : p^c ∣ a)
    (hd : q ∣ (2^s*p^a)^4-1)
    (h : (2^s*p^a)^4-1 ∣ 2^(2^s*p^a)-1)
    (horder : p^e ∣ orderOf (2 : ZMod q)) : p^(e+c) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hd.trans h)
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : 2^s*p^a ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hqord : orderOf (2 : ZMod q) ∣ q-1 :=
    ZMod.orderOf_dvd_card_sub_one htwo
  have hbase : ((2 : ZMod q)^s * (p : ZMod q)^a)^4 = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff 1 ((2^s*p^a)^4) q).mpr
      (Nat.modEq_of_dvd' (Nat.one_le_pow 4 (2^s*p^a) (by omega)) hd)
    simpa using hh.symm
  revert hca
  induction c with
  | zero =>
      intro _
      simpa only [Nat.add_zero] using horder.trans hqord
  | succ c ih =>
      intro hca
      have hprev := ih ((pow_dvd_pow p (by omega : c ≤ c+1)).trans hca)
      have hpc : p^(c+1) ∣ q-1 :=
        (pow_dvd_pow p (by omega : c+1 ≤ e+c)).trans hprev
      obtain ⟨m,hm⟩ := hpc
      obtain ⟨u,hu⟩ := hca
      let x : ZMod q := (p : ZMod q)^u
      have hb : ((2 : ZMod q)^s * x^(p^(c+1)))^4 = 1 := by
        dsimp [x]
        rw [← pow_mul, mul_comm u (p^(c+1)), ← hu]
        exact hbase
      have hx0 : x ≠ 0 := by
        intro hz
        rw [hz, zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero,
          zero_pow (by decide : (4:ℕ) ≠ 0)] at hb
        exact zero_ne_one hb
      have hxe : x^(p^(c+1)*4*m) = 1 := by
        rw [show p^(c+1)*4*m = (q-1)*4 by rw [hm]; ring,
          pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
      rw [mul_pow, ← pow_mul, ← pow_mul] at hb
      have hh := congrArg (fun z : ZMod q => z^m) hb
      change ((2 : ZMod q)^(s*4) * x^(p^(c+1)*4))^m = (1 : ZMod q)^m at hh
      rw [mul_pow, ← pow_mul, ← pow_mul, hxe, mul_one, one_pow] at hh
      have hz : (2 : ZMod q)^(4*s*m) = 1 := by
        simpa only [mul_comm s 4] using hh
      have hpm : p^e ∣ m :=
        ((hp.coprime_iff_not_dvd.mpr hs).pow_left e).dvd_mul_left.mp
          (horder.trans (orderOf_dvd_of_pow_eq_one hz))
      rw [hm, show e+(c+1) = (c+1)+e by omega, pow_add]
      exact Nat.mul_dvd_mul (dvd_refl _) hpm

end HaslerPartial

#print axioms HaslerPartial.exponent_order_prime_power_amplification

namespace HaslerPartial

/-- Amplified Mersenne gcd congruence for any divisor of a Hasler modulus.
    A factor p^c in a adds c powers of p to the congruence modulus. -/
theorem amplified_mersenne_gcd_congruence {n p s a b c : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hs : ¬ p ∣ 4*s)
    (hk : 1 < 2^s*p^a) (hb : b < a) (hca : p^c ∣ a)
    (hcp : n.Coprime p) (hN : n ∣ (2^s*p^a)^4-1)
    (hHasler : (2^s*p^a)^4-1 ∣ 2^(2^s*p^a)-1) :
    n.gcd (2^(2^s*p^b)-1) ≡ n [MOD p^(b+1+c)] := by
  have h := hN.trans hHasler
  let u := 2^s * p ^ b
  let v := p ^ (a - b)
  let A := 2 ^ u - 1
  let S : ℕ := ∑ i ∈ Finset.range v, ((2 : ℕ) ^ u) ^ i
  let G := n.gcd A
  have huv : u * v = 2^s * p ^ a := by
    dsimp [u, v]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hb.le]
  have hfact : S * A = 2 ^ (2^s * p ^ a) - 1 := by
    rw [← huv, pow_mul]
    exact geom_sum_mul_of_one_le (Nat.one_le_pow u 2 (by decide)) v
  obtain ⟨w, hc⟩ : G ∣ n := Nat.gcd_dvd_left _ _
  have hG : G ≠ 0 := by
    intro he
    exact hn (by simp [hc, he])
  have hcpos : w ≠ 0 := by
    intro he
    exact hn (by simp [hc, he])
  have hg : n ∣ S * G := dvd_mul_gcd_of_dvd_mul (hfact.symm ▸ h)
  have hcs : w ∣ S := by
    rw [hc, mul_comm S G, mul_dvd_mul_iff_left hG] at hg
    exact hg
  have hcmod : w ≡ 1 [MOD p ^ (b + 1 + c)] := by
    apply modEq_one_of_prime_divisors hcpos
    intro q hq hqc
    let : Fact q.Prime := ⟨hq⟩
    have hqn : q ∣ n := dvd_trans hqc ⟨G, by simpa only [mul_comm] using hc⟩
    have hqS : q ∣ S := dvd_trans hqc hcs
    have hpow := pow_two_eq_one_of_dvd (dvd_trans hqn h)
    let d := orderOf (2 : ZMod q)
    have hd : d ∣ 2^s * p ^ a := orderOf_dvd_of_pow_eq_one hpow
    have hdu : ¬d ∣ u := by
      intro hdU
      have hpowU : (2 : ZMod q) ^ u = 1 := orderOf_dvd_iff_pow_eq_one.mp hdU
      have hqv : q ∣ v := by
        have hz := (ZMod.natCast_eq_zero_iff S q).mpr hqS
        apply (ZMod.natCast_eq_zero_iff v q).mp
        simpa [S, hpowU] using hz
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqn, hq.dvd_of_dvd_pow hqv⟩) hcp
    obtain ⟨x, y, hx, hy, hxy⟩ := dvd_mul.mp hd
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
    have hbi : b + 1 ≤ i := by
      by_contra hh
      exact hdu (hxy ▸ Nat.mul_dvd_mul hx (pow_dvd_pow _ (by omega)))
    have hpd : p ^ (b + 1) ∣ d := by
      rw [hxy]
      exact dvd_trans (pow_dvd_pow _ hbi) (dvd_mul_left _ _)
    have hstrong : p^(b+1+c) ∣ q-1 :=
      exponent_order_prime_power_amplification hp hq hs hk (by omega) hca
        (hqn.trans hN) hHasler hpd
    exact (Nat.modEq_of_dvd' hq.pos hstrong).symm
  change G ≡ n [MOD p ^ (b + 1 + c)]
  rw [hc]
  simpa using (hcmod.mul_left G).symm

end HaslerPartial

#print axioms HaslerPartial.amplified_mersenne_gcd_congruence

namespace HaslerPartial

/-- The amplified congruence bounds the p-part of the exponent a by a
    fixed divisor of the initial Mersenne number plus one. -/
theorem amplified_predecessor_gcd_bound {p s a c : ℕ}
    (hp : p.Prime) (hs : ¬ p ∣ 4*s) (hac : c+1 ≤ a)
    (hca : p^c ∣ a) (hk : 1 < 2^s*p^a)
    (h : (2^s*p^a)^4-1 ∣ 2^(2^s*p^a)-1) :
    p^(c+1) ∣ (2^s*p^a-1).gcd (2^(2^s)-1)+1 ∧
    p^(c+1) ≤ 2^(2^s) := by
  let k := 2^s*p^a
  have hpk : p ∣ k := (dvd_pow_self p (by omega : a ≠ 0)).trans
    (dvd_mul_left _ _)
  have hc := coprime_sub_one_of_dvd hk.le hp hpk
  have hg := amplified_mersenne_gcd_congruence (n := k-1) (p := p)
    (s := s) (a := a) (b := 0) (c := c) (by omega) hp hs hk (by omega) hca hc
    (Nat.sub_one_dvd_pow_sub_one k 4) h
  have hg' : (k-1).gcd (2^(2^s)-1) ≡ k-1 [MOD p^(c+1)] := by
    simpa [Nat.add_comm] using hg
  have hpk' : p^(c+1) ∣ k := (pow_dvd_pow p hac).trans (dvd_mul_left _ _)
  have hz : k ≡ 0 [MOD p^(c+1)] := Nat.modEq_zero_iff_dvd.mpr hpk'
  have hkpos : 1 ≤ k := by omega
  have hcancel : k-1+1 = k := Nat.sub_add_cancel hkpos
  have hd : p^(c+1) ∣ (k-1).gcd (2^(2^s)-1)+1 :=
    Nat.modEq_zero_iff_dvd.mp ((hg'.add_right 1).trans
      (by rw [hcancel]; exact hz))
  have hM : 1 < (2:ℕ)^(2^s) := one_lt_pow₀ (by decide) (by positivity)
  have hG := Nat.le_of_dvd (by omega : 0 < 2^(2^s)-1)
    (Nat.gcd_dvd_right (k-1) (2^(2^s)-1))
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
  exact ⟨hd, by omega⟩

/-- A large odd prime base constrains the p-part of the predecessor order
    even after amplification by the p-part of the exponent a. -/
theorem amplified_predecessor_order_exponent_bound {p s a e c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hs : ¬ p ∣ 4*s)
    (hlarge : 2^s < 4*p) (ha : 0 < a) (he : 0 < e) (hca : p^c ∣ a)
    (hk : 1 < 2^s*p^a)
    (h : (2^s*p^a)^4-1 ∣ 2^(2^s*p^a)-1)
    (hpe : p^e ∣ orderOf (2 : ZMod (2^s*p^a-1))) :
    2*(e+c) ≤ a := by
  let k := 2^s*p^a
  have hc : (k-1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨q,hq,hqd,hqpe⟩ := prime_order_witness (by omega : 0 < k) hc
    (sub_one_dvd_of_divisibility h) hp he hpe
  have hqd' : q ∣ k^4-1 := hqd.trans (Nat.sub_one_dvd_pow_sub_one k 4)
  have hqp := exponent_order_prime_power_amplification hp hq hs hk he hca hqd' h hqpe
  let m := min a (e+c)
  have hmk : p^m ∣ k := (pow_dvd_pow p (Nat.min_le_left _ _)).trans (dvd_mul_left _ _)
  have hmq : p^m ∣ q-1 := (pow_dvd_pow p (Nat.min_le_right _ _)).trans hqp
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqd.trans (sub_one_dvd_of_divisibility h))
  have hn : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro hh
    subst q
    exact hn (ZMod.natCast_self 2)
  have h2k : 2 ∣ k := (show 2 ∣ 4 by decide).trans (four_dvd_of_divisibility hk h)
  have hc2 := parity_coprime_two_power (e := m) hp hp2
  have hbound := square_le_of_dvd_sub_one hk hq.one_lt hqd
    (hc2.mul_dvd_of_dvd_of_dvd h2k hmk)
    (hc2.mul_dvd_of_dvd_of_dvd (parity_two_dvd_prime_sub_one hq hq2) hmq)
  have hm : 2*m ≤ a := by
    by_contra hn
    have hle : a+1 ≤ 2*m := by omega
    have hpowle : p^(a+1) ≤ p^(2*m) :=
      Nat.le_of_dvd (pow_pos hp.pos _) (pow_dvd_pow p hle)
    have hbound' : 4*p^(2*m) ≤ 2^s*p^a := by
      calc
        4*p^(2*m) = (2*p^m)^2 := by rw [mul_comm 2 m, pow_mul]; ring
        _ ≤ _ := hbound
    have hbad : 4*p^(a+1) ≤ 2^s*p^a :=
      (Nat.mul_le_mul_left 4 hpowle).trans hbound'
    rw [pow_succ] at hbad
    have hstrict := Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hp.pos a)
    nlinarith only [hbad, hstrict]
  have hma : m < a := by omega
  have hme : m = e+c := by
    dsimp [m] at hma ⊢
    omega
  omega

end HaslerPartial

#print axioms HaslerPartial.amplified_predecessor_gcd_bound
#print axioms HaslerPartial.amplified_predecessor_order_exponent_bound

namespace HaslerPartial

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_primality 18533742247 (6 : ZMod 18533742247)
  · exact certPow_eq_one (f := 80) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2*(3^3))*181)*1896229) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
          subst q
          exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
        · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
      · have he : q = 181 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 181)).mp hd
        subst q
        exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
    · have he : q = 1896229 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1896229)).mp hd
      subst q
      exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_primality 116503103764643 (2 : ZMod 116503103764643)
  · exact certPow_eq_one (f := 80) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2*7)*449)*18533742247) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
          subst q
          exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
        · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp hd
          subst q
          exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
      · have he : q = 449 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 449)).mp hd
        subst q
        exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
    · have he : q = 18533742247 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp hd
      subst q
      exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_primality 59649589127497217 (3 : ZMod 59649589127497217)
  · exact certPow_eq_one (f := 80) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((2^9)*116503103764643) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
      subst q
      exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
    · have he : q = 116503103764643 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp hd
      subst q
      exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)

theorem prime_6939437 : Nat.Prime 6939437 := by
  apply lucas_primality 6939437 (2 : ZMod 6939437)
  · exact certPow_eq_one (f := 80) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((((2^2)*7)*139)*1783) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
          subst q
          exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
        · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp hd
          subst q
          exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
      · have he : q = 139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 139)).mp hd
        subst q
        exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
    · have he : q = 1783 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1783)).mp hd
      subst q
      exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)

theorem prime_55515497 : Nat.Prime 55515497 := by
  apply lucas_primality 55515497 (3 : ZMod 55515497)
  · exact certPow_eq_one (f := 80) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((2^3)*6939437) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
      subst q
      exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
    · have he : q = 6939437 := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp hd
      subst q
      exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas_primality 733803839347 (2 : ZMod 733803839347)
  · exact certPow_eq_one (f := 80) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2*3)*2203)*55515497) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
          subst q
          exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
        · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
          subst q
          exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
      · have he : q = 2203 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2203)).mp hd
        subst q
        exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
    · have he : q = 55515497 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp hd
      subst q
      exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721)
  · exact certPow_eq_one (f := 80) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((((2^9)*(3^5))*5)*12497)*733803839347) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
            subst q
            exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
          · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
            subst q
            exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
        · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hd
          subst q
          exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
      · have he : q = 12497 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 12497)).mp hd
        subst q
        exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)
    · have he : q = 733803839347 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp hd
      subst q
      exact certPow_ne_one (f := 80) _ (by norm_num) (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 20000 in
/-- Exact dyadic valuation eight, with dyadic predecessor order. -/
theorem exact_256_of_predecessor_mersenne {k : ℕ} (hk : 1 < k)
    (hmod : k % 512 = 256) (h255 : 255 ∣ k-1)
    (hd : k-1 ∣ 2^256-1) (h : k^4-1 ∣ 2^k-1) : k = 256 := by
  obtain ⟨r,hr⟩ := h255
  have hprod : 255*r ∣ 255*(((641*257)*(65537*274177))*((6700417*67280421310721)*(59649589127497217*5704689200685129054721))) := by
    rw [← hr]
    exact hd
  have hrd : r ∣ (((641*257)*(65537*274177))*((6700417*67280421310721)*(59649589127497217*5704689200685129054721))) :=
    (mul_dvd_mul_iff_left (by decide : (255:ℕ) ≠ 0)).mp hprod
  obtain ⟨u,v,hu,hv,huv⟩ := dvd_mul.mp hrd
  obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp hu
  obtain ⟨z,w,hz,hw,hzw⟩ := dvd_mul.mp hv
  obtain ⟨a,b,ha,hb,hab⟩ := dvd_mul.mp hx
  obtain ⟨c,d,hc,hd',hcd⟩ := dvd_mul.mp hy
  obtain ⟨e,f,he,hf,hef⟩ := dvd_mul.mp hz
  obtain ⟨g,j,hg,hj,hgj⟩ := dvd_mul.mp hw
  have hkEq : k = 255*(((a*b)*(c*d))*((e*f)*(g*j)))+1 := by
    rw [huv,hxy,hzw,hab,hcd,hef,hgj] at hr
    omega
  have hm := pow_two_eq_one_of_dvd h
  clear hr hprod hrd huv hxy hzw hab hcd hef hgj hk hd h
  subst k
  have hpa : Nat.Prime 641 := (by norm_num : Nat.Prime 641)
  have hpb : Nat.Prime 257 := (by norm_num : Nat.Prime 257)
  have hpc : Nat.Prime 65537 := (by norm_num : Nat.Prime 65537)
  have hpd' : Nat.Prime 274177 := (by norm_num : Nat.Prime 274177)
  have hpe : Nat.Prime 6700417 := by norm_num
  have hpf : Nat.Prime 67280421310721 := prime_67280421310721
  have hpg : Nat.Prime 59649589127497217 := prime_59649589127497217
  have hpj : Nat.Prime 5704689200685129054721 := prime_5704689200685129054721
  rcases (Nat.dvd_prime hpa).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hpb).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime hpc).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime hpd').mp hd' with rfl | rfl <;>
    rcases (Nat.dvd_prime hpe).mp he with rfl | rfl <;>
    rcases (Nat.dvd_prime hpf).mp hf with rfl | rfl <;>
    rcases (Nat.dvd_prime hpg).mp hg with rfl | rfl <;>
    rcases (Nat.dvd_prime hpj).mp hj with rfl | rfl
  all_goals (try norm_num at hmod)
  all_goals first | rfl | exact False.elim (certPow_ne_one (f := 256) _ (by norm_num) (by decide) hm)

/-- If the predecessor order is dyadic and k is exactly divisible by 256,
    the only solution is 256. -/
theorem exact_256_of_dyadic_order {k t : ℕ} (hk : 1 < k)
    (hmod : k % 512 = 256) (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (h : k^4-1 ∣ 2^k-1) : k = 256 := by
  have hdk : (2:ℕ)^t ∣ k := by
    rw [← ht]
    exact orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd (sub_one_dvd_of_divisibility h))
  have ht8 : t ≤ 8 := by
    by_contra hn
    have hh : (2:ℕ)^9 ∣ 2^t := pow_dvd_pow 2 (by omega)
    have hh' : 512 ∣ k := hh.trans hdk
    have := Nat.mod_eq_zero_of_dvd hh'
    omega
  have h32 : 32 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
  exact exact_256_of_predecessor_mersenne hk hmod
    (two_fifty_five_dvd_predecessor_of_dyadic_order hk h h32 ht)
    (predecessor_dvd_mersenne_of_dyadic_order (s := 8) ht ht8) h

/-- An unclassified solution below the next dyadic rung must have a small odd prime divisor. -/
theorem small_odd_prime_of_counterexample_not_512_dvd {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (h512 : ¬ 512 ∣ k)
    (hnot : ¬ ∃ n : ℕ, 2 ≤ n ∧ k = 2^(2^n)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ k ∧ (2*p)^2 ≤ k := by
  by_contra hn
  have hlarge : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → k < (2*p)^2 := by
    intro p hp hp2 hpk
    by_contra hsmall
    exact hn ⟨p,hp,hp2,hpk,by omega⟩
  obtain ⟨t,ht⟩ := predecessor_order_is_dyadic_of_large_odd_primes hk h hlarge
  by_cases h128 : 128 ∣ k
  · by_cases h256 : 256 ∣ k
    · have hm : k % 512 = 256 := by
        have h0 := Nat.mod_eq_zero_of_dvd h256
        have h1 : k % 512 ≠ 0 := fun hh => h512 (Nat.dvd_of_mod_eq_zero hh)
        omega
      have he := exact_256_of_dyadic_order hk hm ht h
      exact hnot ⟨3,by decide,by simpa using he⟩
    · have hm : k % 256 = 128 := by
        have h0 := Nat.mod_eq_zero_of_dvd h128
        have h1 : k % 256 ≠ 0 := fun hh => h256 (Nat.dvd_of_mod_eq_zero hh)
        omega
      exact no_exact_128_of_dyadic_order hk hm ht h
  · exact hnot (dyadic_order_classification_below_128_dvd hk h h128 ht)

end HaslerPartial

#print axioms HaslerPartial.prime_6939437
#print axioms HaslerPartial.prime_55515497
#print axioms HaslerPartial.prime_18533742247
#print axioms HaslerPartial.prime_733803839347
#print axioms HaslerPartial.prime_116503103764643
#print axioms HaslerPartial.prime_59649589127497217
#print axioms HaslerPartial.prime_5704689200685129054721
#print axioms HaslerPartial.exact_256_of_predecessor_mersenne
#print axioms HaslerPartial.exact_256_of_dyadic_order
#print axioms HaslerPartial.small_odd_prime_of_counterexample_not_512_dvd

namespace HaslerPartial

/-- No solution can have dyadic factor 256 and a prime odd part. -/
theorem no_256_times_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (256*p)^4-1 ∣ 2^(256*p)-1) : False := by
  have hp55 : 55 < p := prime_odd_part_gt_55 (b := 8) hp hp2 h
  by_cases hp64 : p ≤ 64
  · interval_cases p <;> norm_num at hp
    all_goals
      exact certPow_ne_one (f := 16) _ (by norm_num) (by decide) (pow_two_eq_one_of_dvd h)
  · have hk : 1 < 256*p := by omega
    have hlarge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 256*p → 256*p < (2*q)^2 := by
      intro q hq hq2 hqd
      rcases hq.dvd_mul.mp hqd with hd | hd
      · have he : q ∣ (2:ℕ)^8 := hd
        exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow he))).elim
      · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
        subst q
        nlinarith [Nat.mul_le_mul_right p (show 65 ≤ p by omega)]
    obtain ⟨t,ht⟩ := predecessor_order_is_dyadic_of_large_odd_primes hk h hlarge
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2
    have hmod : (256*p)%512 = 256 := by omega
    have he := exact_256_of_dyadic_order hk hmod ht h
    omega

/-- A solution with prime odd part has 2-adic valuation at least nine. -/
theorem prime_odd_part_requires_nine {p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (2^b*p)^4-1 ∣ 2^(2^b*p)-1) : 9 ≤ b := by
  have hb7 := prime_odd_part_requires_seven hp hp2 h
  by_contra! hb9
  have hb : b = 7 ∨ b = 8 := by omega
  rcases hb with rfl | rfl
  · exact no_128_times_odd_prime hp hp2 h
  · exact no_256_times_odd_prime hp hp2 h

/-- For a prime odd part larger than one quarter of the dyadic factor,
    the predecessor must be a multiple of 255. -/
theorem prime_odd_part_predecessor_dvd_255 {p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hlarge : (2:ℕ)^b < 4*p) (h : (2^b*p)^4-1 ∣ 2^(2^b*p)-1) :
    255 ∣ 2^b*p-1 := by
  have hb := prime_odd_part_requires_nine hp hp2 h
  have htwo : 1 ≤ (2:ℕ)^b := Nat.one_le_pow b 2 (by decide)
  have hk : 1 < 2^b*p := by
    have hle := Nat.mul_le_mul_right p htwo
    have hp1 := hp.one_lt
    omega
  have hall : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2^b*p → 2^b*p < (2*q)^2 := by
    intro q hq hq2 hqd
    rcases hq.dvd_mul.mp hqd with hd | hd
    · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))).elim
    · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      have hh := Nat.mul_lt_mul_of_pos_right hlarge hp.pos
      nlinarith
  obtain ⟨t,ht⟩ := predecessor_order_is_dyadic_of_large_odd_primes hk h hall
  have hd : (2:ℕ)^5 ∣ 2^b := pow_dvd_pow 2 (by omega)
  have h32 : 32 ∣ 2^b*p := hd.trans (dvd_mul_right _ _)
  exact two_fifty_five_dvd_predecessor_of_dyadic_order hk h h32 ht

end HaslerPartial

#print axioms HaslerPartial.no_256_times_odd_prime
#print axioms HaslerPartial.prime_odd_part_requires_nine
#print axioms HaslerPartial.prime_odd_part_predecessor_dvd_255

namespace HaslerPartial

/-- A prime-odd-part number admits a stronger predecessor factor bound.
The small factor pair is incompatible with a pure dyadic cofactor. -/
theorem prime_odd_part_predecessor_factor_gap {p b q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hb : 2 ≤ b) (hq : 1 < q)
    (hd : q ∣ 2^b*p-1) (hmq : 2*p ∣ q-1) :
    12*p ≤ 2^b+4 := by
  have hp0 := hp.pos
  have htwo : 1 ≤ (2:ℕ)^b := Nat.one_le_pow b 2 (by decide)
  have hk : 1 < 2^b*p := by
    have hh := Nat.mul_le_mul_right p htwo
    have hp1 := hp.one_lt
    omega
  obtain ⟨r,hr⟩ := hd
  have hkr : 2^b*p = q*r+1 := by omega
  have hqmod : 1 ≡ q [MOD 2*p] := Nat.modEq_of_dvd' (by omega) hmq
  have hrmod : q*r+1 ≡ r+1 [MOD 2*p] := by
    simpa using (hqmod.symm.mul_right r).add_right 1
  have h2 : (2:ℕ)^1 ∣ 2^b := pow_dvd_pow 2 (by omega)
  have h2p : 2*p ∣ 2^b*p := Nat.mul_dvd_mul (by simpa using h2) (dvd_refl p)
  have hz : 2^b*p ≡ 0 [MOD 2*p] := Nat.modEq_zero_iff_dvd.mpr h2p
  rw [hkr] at hz
  have hrd : 2*p ∣ r+1 := Nat.modEq_zero_iff_dvd.mp (hrmod.symm.trans hz)
  obtain ⟨u,hu⟩ := hmq
  obtain ⟨v,hv⟩ := hrd
  have hqeq : q = 2*p*u+1 := by omega
  have hu1 : 1 ≤ u := by
    by_contra! hh
    have he : u = 0 := by omega
    simp [he] at hqeq
    omega
  have hv1 : 1 ≤ v := by
    by_contra! hh
    have he : v = 0 := by omega
    simp [he] at hv
  have hbal : 2^b+2*u = 4*p*u*v+2*v := by
    apply Nat.eq_of_mul_eq_mul_left hp0
    calc
      p*(2^b+2*u) = 2^b*p+2*p*u := by ring
      _ = q*r+1+2*p*u := by rw [hkr]
      _ = q*(r+1) := by rw [hqeq]; ring
      _ = q*(2*p*v) := by rw [hv]
      _ = p*(4*p*u*v+2*v) := by rw [hqeq]; ring
  have h4 : 4 ∣ (2:ℕ)^b := pow_dvd_pow 2 hb
  have h4uv : 4 ∣ 4*p*u*v := ⟨p*u*v, by ring⟩
  have hu_le : u ≤ u*v := by
    simpa using Nat.mul_le_mul_left u hv1
  have hv_le : v ≤ u*v := by
    simpa using Nat.mul_le_mul_right v hu1
  have huv : 3 ≤ u*v := by
    by_contra! hh
    have hu2 : u ≤ 2 := by omega
    have hv2 : v ≤ 2 := by omega
    interval_cases u <;> interval_cases v <;>
      (try norm_num at hh) <;> (try norm_num at hbal) <;> (try norm_num at h4uv)
    all_goals
      first
      | omega
      | have hpd : p ∣ (2:ℕ)^b := ⟨4, by omega⟩
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd))
  have hcoef : 4*p-2+2 = 4*p := by omega
  have hmul := Nat.mul_le_mul_left (4*p-2) huv
  have he : (4*p-2)*(u*v)+2*(u*v) = 4*p*(u*v) := by
    rw [← Nat.add_mul, hcoef]
  have he3 : (4*p-2)*3+6 = 12*p := by omega
  nlinarith only [hbal,hmul,he,he3,hu_le,hv1]

/-- The odd prime cannot occur in the predecessor order below the improved
factor threshold, which is nearly three times the old one. -/
theorem prime_odd_part_predecessor_order_gap {p b : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hgap : 2^b+4 < 12*p)
    (h : (2^b*p)^4-1 ∣ 2^(2^b*p)-1) :
    ¬ p ∣ orderOf (2 : ZMod (2^b*p-1)) := by
  let k := 2^b*p
  have hb := prime_odd_part_requires_nine hp hp2 h
  have htwo : 1 ≤ (2:ℕ)^b := Nat.one_le_pow b 2 (by decide)
  have hk : 1 < k := by
    have hh := Nat.mul_le_mul_right p htwo
    have hp1 := hp.one_lt
    dsimp [k]
    omega
  have hc : (k-1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  intro hpord
  have hpord' : p^1 ∣ orderOf (2 : ZMod (k-1)) := by simpa [k] using hpord
  obtain ⟨q,hq,hqd,hqord⟩ := prime_order_witness (by omega : 0 < k) hc
    (sub_one_dvd_of_divisibility h) hp (by decide : 0 < (1:ℕ)) hpord'
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqd.trans (sub_one_dvd_of_divisibility h))
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact hne (ZMod.natCast_self 2)
  have hpd : p ∣ q-1 := by
    simpa using hqord.trans (ZMod.orderOf_dvd_card_sub_one hne)
  have hcp : (2:ℕ).Coprime p := by
    simpa using (parity_coprime_two_power (e := 1) hp hp2)
  have hd := hcp.mul_dvd_of_dvd_of_dvd (parity_two_dvd_prime_sub_one hq hq2) hpd
  exact (not_le_of_gt hgap) (prime_odd_part_predecessor_factor_gap hp hp2
    (by omega : 2 ≤ b) hq.one_lt hqd hd)

/-- The improved threshold gives a uniform Mersenne reduction for all b. -/
theorem prime_odd_part_predecessor_mersenne_gap {p b : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hgap : 2^b+4 < 12*p)
    (h : (2^b*p)^4-1 ∣ 2^(2^b*p)-1) :
    2^b*p-1 ∣ 2^(2^b)-1 := by
  have hn := prime_odd_part_predecessor_order_gap hp hp2 hgap h
  have he : 2^b*p = 2^b*p^1 := by simp
  have ht := individual_trim (b := 0) hp he (sub_one_dvd_of_divisibility h)
    (by simpa using hn)
  simpa using ht

/-- At valuation nine the improved reduction applies to every prime odd part. -/
theorem prime_odd_part_512_predecessor_mersenne {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (512*p)^4-1 ∣ 2^(512*p)-1) : 512*p-1 ∣ 2^512-1 := by
  have hp55 := prime_odd_part_gt_55 (b := 9) hp hp2 h
  have hg : (2:ℕ)^9+4 < 12*p := by
    norm_num
    omega
  exact prime_odd_part_predecessor_mersenne_gap hp hp2 hg h

end HaslerPartial

#print axioms HaslerPartial.prime_odd_part_predecessor_factor_gap
#print axioms HaslerPartial.prime_odd_part_predecessor_order_gap
#print axioms HaslerPartial.prime_odd_part_predecessor_mersenne_gap

#print axioms HaslerPartial.prime_odd_part_512_predecessor_mersenne

namespace HaslerPartial

theorem prime_6700417 : Nat.Prime 6700417 := by
  apply lucas_primality 6700417 (5 : ZMod 6700417)
  · exact certPow_eq_one (f := 32) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2^7)*3)*17449) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
        subst q
        exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
      · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
        subst q
        exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
    · have he : q = 17449 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17449)).mp hd
      subst q
      exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas_primality 3853149761 (6 : ZMod 3853149761)
  · exact certPow_eq_one (f := 32) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((((2^6)*5)*719)*16747) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
          subst q
          exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
        · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hd
          subst q
          exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
      · have he : q = 719 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 719)).mp hd
        subst q
        exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
    · have he : q = 16747 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 16747)).mp hd
      subst q
      exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply lucas_primality 1238926361552897 (3 : ZMod 1238926361552897)
  · exact certPow_eq_one (f := 64) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2^11)*157)*3853149761) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
        subst q
        exact certPow_ne_one (f := 64) _ (by norm_num) (by decide)
      · have he : q = 157 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 157)).mp hd
        subst q
        exact certPow_ne_one (f := 64) _ (by norm_num) (by decide)
    · have he : q = 3853149761 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp hd
      subst q
      exact certPow_ne_one (f := 64) _ (by norm_num) (by decide)

theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  apply lucas_primality 31618624099079 (17 : ZMod 31618624099079)
  · exact certPow_eq_one (f := 48) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2*1789)*10079)*876769) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
          subst q
          exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
        · have he : q = 1789 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1789)).mp hd
          subst q
          exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
      · have he : q = 10079 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 10079)).mp hd
        subst q
        exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
    · have he : q = 876769 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 876769)).mp hd
      subst q
      exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)

theorem prime_10608557 : Nat.Prime 10608557 := by
  apply lucas_primality 10608557 (2 : ZMod 10608557)
  · exact certPow_eq_one (f := 32) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((((2^2)*7)*223)*1699) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
          subst q
          exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
        · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp hd
          subst q
          exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
      · have he : q = 223 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 223)).mp hd
        subst q
        exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
    · have he : q = 1699 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1699)).mp hd
      subst q
      exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)

theorem prime_10948139 : Nat.Prime 10948139 := by
  apply lucas_primality 10948139 (2 : ZMod 10948139)
  · exact certPow_eq_one (f := 32) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2*23)*(29^2))*283) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
          subst q
          exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
        · have he : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp hd
          subst q
          exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
      · have he : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
    · have he : q = 283 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 283)).mp hd
      subst q
      exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)

theorem prime_6130957841 : Nat.Prime 6130957841 := by
  apply lucas_primality 6130957841 (3 : ZMod 6130957841)
  · exact certPow_eq_one (f := 48) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((((2^4)*5)*7)*10948139) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
          subst q
          exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
        · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hd
          subst q
          exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
      · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp hd
        subst q
        exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
    · have he : q = 10948139 := (Nat.prime_dvd_prime_iff_eq hq prime_10948139).mp hd
      subst q
      exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)

theorem prime_220714482277 : Nat.Prime 220714482277 := by
  apply lucas_primality 220714482277 (5 : ZMod 220714482277)
  · exact certPow_eq_one (f := 48) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2^2)*(3^2))*6130957841) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
        subst q
        exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
      · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
    · have he : q = 6130957841 := (Nat.prime_dvd_prime_iff_eq hq prime_6130957841).mp hd
      subst q
      exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)

theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply lucas_primality 9243081088796207 (5 : ZMod 9243081088796207)
  · exact certPow_eq_one (f := 64) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((2*20939)*220714482277) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
        subst q
        exact certPow_ne_one (f := 64) _ (by norm_num) (by decide)
      · have he : q = 20939 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 20939)).mp hd
        subst q
        exact certPow_ne_one (f := 64) _ (by norm_num) (by decide)
    · have he : q = 220714482277 := (Nat.prime_dvd_prime_iff_eq hq prime_220714482277).mp hd
      subst q
      exact certPow_ne_one (f := 64) _ (by norm_num) (by decide)

theorem prime_1604753 : Nat.Prime 1604753 := by
  apply lucas_primality 1604753 (3 : ZMod 1604753)
  · exact certPow_eq_one (f := 32) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((2^4)*100297) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
      subst q
      exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
    · have he : q = 100297 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 100297)).mp hd
      subst q
      exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)

theorem prime_41723579 : Nat.Prime 41723579 := by
  apply lucas_primality 41723579 (2 : ZMod 41723579)
  · exact certPow_eq_one (f := 32) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((2*13)*1604753) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
        subst q
        exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
      · have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp hd
        subst q
        exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
    · have he : q = 1604753 := (Nat.prime_dvd_prime_iff_eq hq prime_1604753).mp hd
      subst q
      exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)

theorem prime_83447159 : Nat.Prime 83447159 := by
  apply lucas_primality 83447159 (11 : ZMod 83447159)
  · exact certPow_eq_one (f := 32) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (2*41723579) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
      subst q
      exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)
    · have he : q = 41723579 := (Nat.prime_dvd_prime_iff_eq hq prime_41723579).mp hd
      subst q
      exact certPow_ne_one (f := 32) _ (by norm_num) (by decide)

theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  apply lucas_primality 25353082741699 (2 : ZMod 25353082741699)
  · exact certPow_eq_one (f := 48) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2*(3^2))*16879)*83447159) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
          subst q
          exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
        · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
      · have he : q = 16879 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 16879)).mp hd
        subst q
        exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)
    · have he : q = 83447159 := (Nat.prime_dvd_prime_iff_eq hq prime_83447159).mp hd
      subst q
      exact certPow_ne_one (f := 48) _ (by norm_num) (by decide)

theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply lucas_primality 1057372046781162536274034354686893329625329 (11 : ZMod 1057372046781162536274034354686893329625329)
  · exact certPow_eq_one (f := 144) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((((((2^4)*3)*8861)*10608557)*9243081088796207)*25353082741699) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · rcases hq.dvd_mul.mp hd with hd | hd
            · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
              subst q
              exact certPow_ne_one (f := 144) _ (by norm_num) (by decide)
            · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
              subst q
              exact certPow_ne_one (f := 144) _ (by norm_num) (by decide)
          · have he : q = 8861 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 8861)).mp hd
            subst q
            exact certPow_ne_one (f := 144) _ (by norm_num) (by decide)
        · have he : q = 10608557 := (Nat.prime_dvd_prime_iff_eq hq prime_10608557).mp hd
          subst q
          exact certPow_ne_one (f := 144) _ (by norm_num) (by decide)
      · have he : q = 9243081088796207 := (Nat.prime_dvd_prime_iff_eq hq prime_9243081088796207).mp hd
        subst q
        exact certPow_ne_one (f := 144) _ (by norm_num) (by decide)
    · have he : q = 25353082741699 := (Nat.prime_dvd_prime_iff_eq hq prime_25353082741699).mp hd
      subst q
      exact certPow_ne_one (f := 144) _ (by norm_num) (by decide)

theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply lucas_primality 93461639715357977769163558199606896584051237541638188580280321 (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321)
  · exact certPow_eq_one (f := 208) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((((((2^11)*3)*5)*7)*13)*31618624099079)*1057372046781162536274034354686893329625329) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · rcases hq.dvd_mul.mp hd with hd | hd
            · rcases hq.dvd_mul.mp hd with hd | hd
              · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
                subst q
                exact certPow_ne_one (f := 208) _ (by norm_num) (by decide)
              · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
                subst q
                exact certPow_ne_one (f := 208) _ (by norm_num) (by decide)
            · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hd
              subst q
              exact certPow_ne_one (f := 208) _ (by norm_num) (by decide)
          · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp hd
            subst q
            exact certPow_ne_one (f := 208) _ (by norm_num) (by decide)
        · have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp hd
          subst q
          exact certPow_ne_one (f := 208) _ (by norm_num) (by decide)
      · have he : q = 31618624099079 := (Nat.prime_dvd_prime_iff_eq hq prime_31618624099079).mp hd
        subst q
        exact certPow_ne_one (f := 208) _ (by norm_num) (by decide)
    · have he : q = 1057372046781162536274034354686893329625329 := (Nat.prime_dvd_prime_iff_eq hq prime_1057372046781162536274034354686893329625329).mp hd
      subst q
      exact certPow_ne_one (f := 208) _ (by norm_num) (by decide)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 20000 in
set_option exponentiation.threshold 2048 in
/-- Exact valuation nine with a predecessor dividing the fixed Mersenne number. -/
theorem no_exact_512_of_predecessor_mersenne {k : ℕ} (hk : 1 < k)
    (hmod : k % 1024 = 512) (h255 : 255 ∣ k-1)
    (hd : k-1 ∣ 2^512-1) (h : k^4-1 ∣ 2^k-1) : False := by
  obtain ⟨r,hr⟩ := h255
  have hprod : 255*r ∣ 255*(((257*(641*274177))*((6700417*67280421310721)*(59649589127497217*5704689200685129054721)))*(65537*(1238926361552897*93461639715357977769163558199606896584051237541638188580280321))) := by
    rw [← hr]
    exact hd
  have hrd : r ∣ (((257*(641*274177))*((6700417*67280421310721)*(59649589127497217*5704689200685129054721)))*(65537*(1238926361552897*93461639715357977769163558199606896584051237541638188580280321))) :=
    (mul_dvd_mul_iff_left (by decide : (255:ℕ) ≠ 0)).mp hprod
  obtain ⟨u,v,hu,hv,heuv⟩ := dvd_mul.mp hrd
  obtain ⟨u1,v1,hu1,hv1,he1⟩ := dvd_mul.mp hu
  obtain ⟨u2,v2,hu2,hv2,he2⟩ := dvd_mul.mp hu1
  obtain ⟨u3,v3,hu3,hv3,he3⟩ := dvd_mul.mp hv2
  obtain ⟨u4,v4,hu4,hv4,he4⟩ := dvd_mul.mp hv1
  obtain ⟨u5,v5,hu5,hv5,he5⟩ := dvd_mul.mp hu4
  obtain ⟨u6,v6,hu6,hv6,he6⟩ := dvd_mul.mp hv4
  obtain ⟨u7,v7,hu7,hv7,he7⟩ := dvd_mul.mp hv
  obtain ⟨u8,v8,hu8,hv8,he8⟩ := dvd_mul.mp hv7
  have hkEq : k = 255*(((u2*(u3*v3))*((u5*v5)*(u6*v6)))*(u7*(u8*v8)))+1 := by
    rw [heuv,he1,he2,he3,he4,he5,he6,he7,he8] at hr
    omega
  have hm := pow_two_eq_one_of_dvd h
  clear hr hprod hrd heuv he1 he2 he3 he4 he5 he6 he7 he8 hk hd h
  have hp_u2 : Nat.Prime 257 := (by norm_num : Nat.Prime 257)
  have hp_u3 : Nat.Prime 641 := (by norm_num : Nat.Prime 641)
  have hp_v3 : Nat.Prime 274177 := (by norm_num : Nat.Prime 274177)
  have hp_u5 : Nat.Prime 6700417 := prime_6700417
  have hp_v5 : Nat.Prime 67280421310721 := prime_67280421310721
  have hp_u6 : Nat.Prime 59649589127497217 := prime_59649589127497217
  have hp_v6 : Nat.Prime 5704689200685129054721 := prime_5704689200685129054721
  have hp_u7 : Nat.Prime 65537 := (by norm_num : Nat.Prime 65537)
  have hp_u8 : Nat.Prime 1238926361552897 := prime_1238926361552897
  have hp_v8 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := prime_93461639715357977769163558199606896584051237541638188580280321
  have hBmod : (u7*(u8*v8)) ≡ 1 [MOD 1024] := by
    rcases (Nat.dvd_prime hp_u7).mp hu7 with rfl | rfl <;>
    rcases (Nat.dvd_prime hp_u8).mp hu8 with rfl | rfl <;>
    rcases (Nat.dvd_prime hp_v8).mp hv8 with rfl | rfl <;>
    decide
  have hmrel : 255*((u2*(u3*v3))*((u5*v5)*(u6*v6)))+1 ≡ k [MOD 1024] := by
    rw [hkEq]
    simpa only [mul_one] using ((hBmod.symm.mul_left ((u2*(u3*v3))*((u5*v5)*(u6*v6)))).mul_left 255).add_right 1
  change (255*((u2*(u3*v3))*((u5*v5)*(u6*v6)))+1)%1024 = k%1024 at hmrel
  have hmA : (255*((u2*(u3*v3))*((u5*v5)*(u6*v6)))+1)%1024 = 512 := hmrel.trans hmod
  clear hmrel hBmod hmod
  subst k
  rcases (Nat.dvd_prime hp_u2).mp hu2 with rfl | rfl <;>
  rcases (Nat.dvd_prime hp_u3).mp hu3 with rfl | rfl <;>
  rcases (Nat.dvd_prime hp_v3).mp hv3 with rfl | rfl <;>
  rcases (Nat.dvd_prime hp_u5).mp hu5 with rfl | rfl <;>
  rcases (Nat.dvd_prime hp_v5).mp hv5 with rfl | rfl <;>
  rcases (Nat.dvd_prime hp_u6).mp hu6 with rfl | rfl <;>
  rcases (Nat.dvd_prime hp_v6).mp hv6 with rfl | rfl <;>
  (try norm_num at hmA)
  all_goals rcases (Nat.dvd_prime hp_u7).mp hu7 with rfl | rfl
  all_goals rcases (Nat.dvd_prime hp_u8).mp hu8 with rfl | rfl
  all_goals rcases (Nat.dvd_prime hp_v8).mp hv8 with rfl | rfl
  all_goals exact (certPow_ne_one (f := 512) _ (by norm_num) (by decide)) hm

/-- No Hasler solution has the form 512*p with p an odd prime. -/
theorem no_512_times_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (512*p)^4-1 ∣ 2^(512*p)-1) : False := by
  have hk : 1 < 512*p := by have := hp.one_lt; omega
  have hd := prime_odd_part_512_predecessor_mersenne hp hp2 h
  have ho : orderOf (2 : ZMod (512*p-1)) ∣ 512 :=
    orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd hd)
  obtain ⟨t,ht,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show orderOf (2 : ZMod (512*p-1)) ∣ 2^9 from ho)
  have h32 : 32 ∣ 512*p := (show 32 ∣ (512:ℕ) by decide).trans (dvd_mul_right 512 p)
  have h255 := two_fifty_five_dvd_predecessor_of_dyadic_order hk h h32 he
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2
  have hmod : (512*p)%1024 = 512 := by omega
  exact no_exact_512_of_predecessor_mersenne hk hmod h255 hd h

theorem prime_odd_part_requires_ten {p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (2^b*p)^4-1 ∣ 2^(2^b*p)-1) : 10 ≤ b := by
  have hb := prime_odd_part_requires_nine hp hp2 h
  by_contra! hn
  have he : b = 9 := by omega
  subst b
  exact no_512_times_odd_prime hp hp2 h

end HaslerPartial

#print axioms HaslerPartial.prime_6700417
#print axioms HaslerPartial.prime_3853149761
#print axioms HaslerPartial.prime_1238926361552897
#print axioms HaslerPartial.prime_31618624099079
#print axioms HaslerPartial.prime_10608557
#print axioms HaslerPartial.prime_10948139
#print axioms HaslerPartial.prime_6130957841
#print axioms HaslerPartial.prime_220714482277
#print axioms HaslerPartial.prime_9243081088796207
#print axioms HaslerPartial.prime_1604753
#print axioms HaslerPartial.prime_41723579
#print axioms HaslerPartial.prime_83447159
#print axioms HaslerPartial.prime_25353082741699
#print axioms HaslerPartial.prime_1057372046781162536274034354686893329625329
#print axioms HaslerPartial.prime_93461639715357977769163558199606896584051237541638188580280321
#print axioms HaslerPartial.no_exact_512_of_predecessor_mersenne
#print axioms HaslerPartial.no_512_times_odd_prime
#print axioms HaslerPartial.prime_odd_part_requires_ten

namespace HaslerPartial

/-- Exact two-adic valuation nine is impossible if the predecessor order is dyadic. -/
theorem no_exact_512_of_dyadic_order {k t : ℕ} (hk : 1 < k)
    (hmod : k % 1024 = 512) (ht : orderOf (2 : ZMod (k-1)) = 2^t)
    (h : k^4-1 ∣ 2^k-1) : False := by
  have hdk : (2:ℕ)^t ∣ k := by
    rw [← ht]
    exact orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd (sub_one_dvd_of_divisibility h))
  have ht9 : t ≤ 9 := by
    by_contra hn
    have hh : (2:ℕ)^10 ∣ 2^t := pow_dvd_pow 2 (by omega)
    have hh' : 1024 ∣ k := hh.trans hdk
    have := Nat.mod_eq_zero_of_dvd hh'
    omega
  have h32 : 32 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
  exact no_exact_512_of_predecessor_mersenne hk hmod
    (two_fifty_five_dvd_predecessor_of_dyadic_order hk h h32 ht)
    (predecessor_dvd_mersenne_of_dyadic_order (s := 9) ht ht9) h

/-- Classification for all dyadic predecessor orders when 1024 does not divide k. -/
theorem dyadic_order_classification_below_1024_dvd {k t : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (h1024 : ¬ 1024 ∣ k)
    (ht : orderOf (2 : ZMod (k-1)) = 2^t) :
    ∃ n : ℕ, 2 ≤ n ∧ k = 2^(2^n) := by
  by_cases h512 : 512 ∣ k
  · have hm : k % 1024 = 512 := by
      have h0 := Nat.mod_eq_zero_of_dvd h512
      have h1 : k % 1024 ≠ 0 := fun hh => h1024 (Nat.dvd_of_mod_eq_zero hh)
      omega
    exact False.elim (no_exact_512_of_dyadic_order hk hm ht h)
  · by_cases h256 : 256 ∣ k
    · have hm : k % 512 = 256 := by
        have h0 := Nat.mod_eq_zero_of_dvd h256
        have h1 : k % 512 ≠ 0 := fun hh => h512 (Nat.dvd_of_mod_eq_zero hh)
        omega
      have he := exact_256_of_dyadic_order hk hm ht h
      exact ⟨3, by decide, by simpa using he⟩
    · by_cases h128 : 128 ∣ k
      · have hm : k % 256 = 128 := by
          have h0 := Nat.mod_eq_zero_of_dvd h128
          have h1 : k % 256 ≠ 0 := fun hh => h256 (Nat.dvd_of_mod_eq_zero hh)
          omega
        exact False.elim (no_exact_128_of_dyadic_order hk hm ht h)
      · exact dyadic_order_classification_below_128_dvd hk h h128 ht

/-- A counterexample either is divisible by 1024 or has a small odd prime divisor. -/
theorem small_odd_prime_of_counterexample_not_1024_dvd {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (h1024 : ¬ 1024 ∣ k)
    (hnot : ¬ ∃ n : ℕ, 2 ≤ n ∧ k = 2^(2^n)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ k ∧ (2*p)^2 ≤ k := by
  by_contra hn
  have hlarge : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → k < (2*p)^2 := by
    intro p hp hp2 hpk
    by_contra hsmall
    exact hn ⟨p,hp,hp2,hpk,by omega⟩
  obtain ⟨t,ht⟩ := predecessor_order_is_dyadic_of_large_odd_primes hk h hlarge
  exact hnot (dyadic_order_classification_below_1024_dvd hk h h1024 ht)

end HaslerPartial

#print axioms HaslerPartial.no_exact_512_of_dyadic_order
#print axioms HaslerPartial.dyadic_order_classification_below_1024_dvd
#print axioms HaslerPartial.small_odd_prime_of_counterexample_not_1024_dvd

namespace HaslerPartial

/-- A larger gap for a divisor of k-1 in the progression 1 modulo 2*m.
The exceptional smallest factorization is excluded separately. -/
theorem predecessor_factor_gap_general {k q m : ℕ} (hk : 1 < k)
    (hq : 1 < q) (hm : 0 < m) (hodd : Odd m) (h4 : 4 ∣ k)
    (hdiv : q ∣ k-1) (hdk : 2*m ∣ k) (hdq : 2*m ∣ q-1)
    (hex : k ≠ 4*m^2) : 12*m^2 ≤ k+4*m := by
  obtain ⟨r,hr⟩ := hdiv
  have hkr : k = q*r+1 := by omega
  have hqmod : 1 ≡ q [MOD 2*m] := Nat.modEq_of_dvd' (by omega) hdq
  have hrmod : q*r+1 ≡ r+1 [MOD 2*m] := by
    simpa using (hqmod.symm.mul_right r).add_right 1
  have hz : k ≡ 0 [MOD 2*m] := Nat.modEq_zero_iff_dvd.mpr hdk
  rw [hkr] at hz
  have hdr := Nat.modEq_zero_iff_dvd.mp (hrmod.symm.trans hz)
  obtain ⟨u,hu⟩ := hdq
  obtain ⟨v,hv⟩ := hdr
  have hqe : q = 2*m*u+1 := by omega
  have hu1 : 1 ≤ u := by
    by_contra! hh
    have he : u = 0 := by omega
    simp [he] at hqe
    omega
  have hv1 : 1 ≤ v := by
    by_contra! hh
    have he : v = 0 := by omega
    simp [he] at hv
  have hbal : k+2*m*u = 4*m^2*(u*v)+2*m*v := by
    calc
      k+2*m*u = q*r+1+2*m*u := by rw [hkr]
      _ = q*(r+1) := by rw [hqe]; ring
      _ = q*(2*m*v) := by rw [hv]
      _ = 4*m^2*(u*v)+2*m*v := by rw [hqe]; ring
  have hu_le : u ≤ u*v := by
    simpa using Nat.mul_le_mul_left u hv1
  have hv_le : v ≤ u*v := by
    simpa using Nat.mul_le_mul_right v hu1
  obtain ⟨w,hw⟩ := hodd
  have hprod : 3 ≤ u*v := by
    by_contra! hh
    have hu2 : u ≤ 2 := by omega
    have hv2 : v ≤ 2 := by omega
    interval_cases u <;> interval_cases v <;>
      (try norm_num at hh) <;> (try norm_num at hbal)
    all_goals omega
  have hmle : 2*m ≤ 4*m^2 := by
    nlinarith only [Nat.mul_le_mul_left m (show 1 ≤ m by omega)]
  have hcoef : 4*m^2-2*m+2*m = 4*m^2 := by omega
  have hmul := Nat.mul_le_mul_left (4*m^2-2*m) hprod
  have hsum : (4*m^2-2*m)*(u*v)+2*m*(u*v) = 4*m^2*(u*v) := by
    rw [← Nat.add_mul,hcoef]
  have hthree : (4*m^2-2*m)*3+6*m = 12*m^2 := by omega
  have hU := Nat.mul_le_mul_left (2*m) hu_le
  have hV := Nat.mul_le_mul_left (2*m) hv1
  simp only [mul_one] at hV
  omega

/-- Strengthened predecessor order bound, for every odd prime power. -/
theorem odd_prime_power_predecessor_gap_general {k p e : ℕ} (hk : 1 < k)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (h : k^4-1 ∣ 2^k-1) (hpe : p^e ∣ orderOf (2 : ZMod (k-1))) :
    12*(p^e)^2 ≤ k+4*p^e := by
  have hc : (k-1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨q,hq,hqd,hqpe⟩ := prime_order_witness (by omega : 0 < k) hc
    (sub_one_dvd_of_divisibility h) hp he hpe
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqd.trans (sub_one_dvd_of_divisibility h))
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro hh
    subst q
    exact hne (ZMod.natCast_self 2)
  have hmk := hqpe.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hmq := hqpe.trans (ZMod.orderOf_dvd_card_sub_one hne)
  have hc2 := parity_coprime_two_power (e := e) hp hp2
  have h4 := four_dvd_of_divisibility hk h
  have h2k : 2 ∣ k := (show 2 ∣ 4 by decide).trans h4
  have hex : k ≠ 4*(p^e)^2 := by
    intro hh
    have hh' : k = 4*p^(e*2) := by rw [hh,pow_mul]
    rw [hh'] at h
    exact no_four_times_odd_prime_pow hp hp2 (by omega : e*2 ≠ 0) h
  exact predecessor_factor_gap_general hk hq.one_lt (pow_pos hp.pos e)
    ((hp.odd_of_ne_two hp2).pow) h4 hqd
    (hc2.mul_dvd_of_dvd_of_dvd h2k hmk)
    (hc2.mul_dvd_of_dvd_of_dvd (parity_two_dvd_prime_sub_one hq hq2) hmq) hex

/-- The stronger gap also forces the predecessor order to be dyadic. -/
theorem predecessor_order_is_dyadic_of_prime_gap {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1)
    (hlarge : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → k+4*p < 12*p^2) :
    ∃ t : ℕ, orderOf (2 : ZMod (k-1)) = 2^t := by
  let d := orderOf (2 : ZMod (k-1))
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one
    (pow_two_eq_one_of_dvd (sub_one_dvd_of_divisibility h))
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
  have hall : ∀ {p : ℕ}, p.Prime → p ∣ d → p = 2 := by
    intro p hp hpd
    by_contra hp2
    have hbound := odd_prime_power_predecessor_gap_general hk hp hp2
      (by decide : 0 < (1:ℕ)) h (by simpa [d] using hpd)
    exact (not_le_of_gt (hlarge p hp hp2 (hpd.trans hdk))) (by simpa using hbound)
  exact ⟨d.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hdpos.ne' hall⟩

/-- Improved general counterexample condition, without new Mersenne factorizations. -/
theorem small_odd_prime_gap_of_counterexample_not_1024_dvd {k : ℕ} (hk : 1 < k)
    (h : k^4-1 ∣ 2^k-1) (h1024 : ¬ 1024 ∣ k)
    (hnot : ¬ ∃ n : ℕ, 2 ≤ n ∧ k = 2^(2^n)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ k ∧ 12*p^2 ≤ k+4*p := by
  by_contra hn
  have hlarge : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → k+4*p < 12*p^2 := by
    intro p hp hp2 hpk
    by_contra hsmall
    exact hn ⟨p,hp,hp2,hpk,by omega⟩
  obtain ⟨t,ht⟩ := predecessor_order_is_dyadic_of_prime_gap hk h hlarge
  exact hnot (dyadic_order_classification_below_1024_dvd hk h h1024 ht)

end HaslerPartial

#print axioms HaslerPartial.predecessor_factor_gap_general
#print axioms HaslerPartial.odd_prime_power_predecessor_gap_general
#print axioms HaslerPartial.predecessor_order_is_dyadic_of_prime_gap
#print axioms HaslerPartial.small_odd_prime_gap_of_counterexample_not_1024_dvd

namespace HaslerPartial

/-- Stronger factor gap at exact two-adic valuation two. -/
theorem predecessor_factor_gap_four_mod_eight {k q m : ℕ} (hk : 1 < k)
    (hq : 1 < q) (hm : 0 < m) (hodd : Odd m) (h4 : 4 ∣ k)
    (hdiv : q ∣ k-1) (hdk : 2*m ∣ k) (hdq : 2*m ∣ q-1)
    (hex : k ≠ 4*m^2) (hk8 : k % 8 = 4) : 20*m^2 ≤ k+8*m := by
  obtain ⟨r,hr⟩ := hdiv
  have hkr : k = q*r+1 := by omega
  have hqmod : 1 ≡ q [MOD 2*m] := Nat.modEq_of_dvd' (by omega) hdq
  have hrmod : q*r+1 ≡ r+1 [MOD 2*m] := by
    simpa using (hqmod.symm.mul_right r).add_right 1
  have hz : k ≡ 0 [MOD 2*m] := Nat.modEq_zero_iff_dvd.mpr hdk
  rw [hkr] at hz
  have hdr := Nat.modEq_zero_iff_dvd.mp (hrmod.symm.trans hz)
  obtain ⟨u,hu⟩ := hdq
  obtain ⟨v,hv⟩ := hdr
  have hqe : q = 2*m*u+1 := by omega
  have hu1 : 1 ≤ u := by
    by_contra! hh
    have he : u = 0 := by omega
    simp [he] at hqe
    omega
  have hv1 : 1 ≤ v := by
    by_contra! hh
    have he : v = 0 := by omega
    simp [he] at hv
  have hbal : k+2*m*u = 4*m^2*(u*v)+2*m*v := by
    calc
      k+2*m*u = q*r+1+2*m*u := by rw [hkr]
      _ = q*(r+1) := by rw [hqe]; ring
      _ = q*(2*m*v) := by rw [hv]
      _ = 4*m^2*(u*v)+2*m*v := by rw [hqe]; ring
  have hu_le : u ≤ u*v := by
    simpa using Nat.mul_le_mul_left u hv1
  have hv_le : v ≤ u*v := by
    simpa using Nat.mul_le_mul_right v hu1
  have hoddSq : Odd (m^2) := hodd.pow
  obtain ⟨w,hw⟩ := hodd
  obtain ⟨z,hzsq⟩ := hoddSq
  have hprod : 5 ≤ u*v := by
    by_contra! hh
    have hu2 : u ≤ 4 := by omega
    have hv2 : v ≤ 4 := by omega
    interval_cases u <;> interval_cases v <;>
      (try norm_num at hh) <;> (try norm_num at hbal)
    all_goals omega
  have hmle : 2*m ≤ 4*m^2 := by
    nlinarith only [Nat.mul_le_mul_left m (show 1 ≤ m by omega)]
  have hcoef : 4*m^2-2*m+2*m = 4*m^2 := by omega
  have hmul := Nat.mul_le_mul_left (4*m^2-2*m) hprod
  have hsum : (4*m^2-2*m)*(u*v)+2*m*(u*v) = 4*m^2*(u*v) := by
    rw [← Nat.add_mul,hcoef]
  have hfive : (4*m^2-2*m)*5+10*m = 20*m^2 := by omega
  have hU := Nat.mul_le_mul_left (2*m) hu_le
  have hV := Nat.mul_le_mul_left (2*m) hv1
  simp only [mul_one] at hV
  omega

/-- Stronger order bound at exact two-adic valuation two. -/
theorem odd_prime_power_predecessor_gap_four_mod_eight {k p e : ℕ} (hk : 1 < k)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hk8 : k % 8 = 4) (h : k^4-1 ∣ 2^k-1) (hpe : p^e ∣ orderOf (2 : ZMod (k-1))) :
    20*(p^e)^2 ≤ k+8*p^e := by
  have hc : (k-1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨q,hq,hqd,hqpe⟩ := prime_order_witness (by omega : 0 < k) hc
    (sub_one_dvd_of_divisibility h) hp he hpe
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqd.trans (sub_one_dvd_of_divisibility h))
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro hh
    subst q
    exact hne (ZMod.natCast_self 2)
  have hmk := hqpe.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hmq := hqpe.trans (ZMod.orderOf_dvd_card_sub_one hne)
  have hc2 := parity_coprime_two_power (e := e) hp hp2
  have h4 := four_dvd_of_divisibility hk h
  have h2k : 2 ∣ k := (show 2 ∣ 4 by decide).trans h4
  have hex : k ≠ 4*(p^e)^2 := by
    intro hh
    have hh' : k = 4*p^(e*2) := by rw [hh,pow_mul]
    rw [hh'] at h
    exact no_four_times_odd_prime_pow hp hp2 (by omega : e*2 ≠ 0) h
  exact predecessor_factor_gap_four_mod_eight hk hq.one_lt (pow_pos hp.pos e)
    ((hp.odd_of_ne_two hp2).pow) h4 hqd
    (hc2.mul_dvd_of_dvd_of_dvd h2k hmk)
    (hc2.mul_dvd_of_dvd_of_dvd (parity_two_dvd_prime_sub_one hq hq2) hmq) hex hk8

/-- Dyadic reduction in the exact two-adic valuation two case. -/
theorem predecessor_order_is_dyadic_of_four_mod_eight_gap {k : ℕ} (hk : 1 < k)
    (hk8 : k % 8 = 4) (h : k^4-1 ∣ 2^k-1)
    (hlarge : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → k+8*p < 20*p^2) :
    ∃ t : ℕ, orderOf (2 : ZMod (k-1)) = 2^t := by
  let d := orderOf (2 : ZMod (k-1))
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one
    (pow_two_eq_one_of_dvd (sub_one_dvd_of_divisibility h))
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
  have hall : ∀ {p : ℕ}, p.Prime → p ∣ d → p = 2 := by
    intro p hp hpd
    by_contra hp2
    have hbound := odd_prime_power_predecessor_gap_four_mod_eight hk hp hp2
      (by decide : 0 < (1:ℕ)) hk8 h (by simpa [d] using hpd)
    exact (not_le_of_gt (hlarge p hp hp2 (hpd.trans hdk))) (by simpa using hbound)
  exact ⟨d.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hdpos.ne' hall⟩

/-- Every solution of exact two-adic valuation two has a smaller odd prime factor. -/
theorem small_odd_prime_gap_of_four_mod_eight {k : ℕ} (hk : 1 < k)
    (hk8 : k % 8 = 4) (h : k^4-1 ∣ 2^k-1) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ k ∧ 20*p^2 ≤ k+8*p := by
  by_contra hn
  have hlarge : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → k+8*p < 20*p^2 := by
    intro p hp hp2 hpk
    by_contra hsmall
    exact hn ⟨p,hp,hp2,hpk,by omega⟩
  obtain ⟨t,ht⟩ := predecessor_order_is_dyadic_of_four_mod_eight_gap hk hk8 h hlarge
  have h1024 : ¬ 1024 ∣ k := by
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd ((show 8 ∣ 1024 by decide).trans hd)
    omega
  obtain ⟨n,hn,hkn⟩ := dyadic_order_classification_below_1024_dvd hk h h1024 ht
  have hn4 : 4 ≤ (2:ℕ)^n := by
    have hh : (2:ℕ)^2 ∣ 2^n := pow_dvd_pow 2 hn
    exact Nat.le_of_dvd (pow_pos (by decide) _) hh
  have hd : (2:ℕ)^3 ∣ k := by
    rw [hkn]
    exact pow_dvd_pow 2 (by omega)
  have hz := Nat.mod_eq_zero_of_dvd hd
  omega

end HaslerPartial

#print axioms HaslerPartial.predecessor_factor_gap_four_mod_eight
#print axioms HaslerPartial.odd_prime_power_predecessor_gap_four_mod_eight
#print axioms HaslerPartial.predecessor_order_is_dyadic_of_four_mod_eight_gap
#print axioms HaslerPartial.small_odd_prime_gap_of_four_mod_eight

namespace HaslerPartial

/-- For an odd semiprime part at exact two-adic valuation two,
    the larger prime is at least five times the smaller minus two. -/
theorem four_semiprime_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≤ q)
    (h : (4*p*q)^4-1 ∣ 2^(4*p*q)-1) : 5*p ≤ q+2 := by
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hk : 1 < 4*p*q := by nlinarith [Nat.mul_le_mul hp1.le hq1.le]
  have hod : Odd (p*q) := (hp.odd_of_ne_two hp2).mul (hq.odd_of_ne_two hq2)
  obtain ⟨t,ht⟩ := hod
  have hk8 : (4*p*q)%8 = 4 := by
    rw [show 4*p*q = 4*(p*q) by ring, ht]
    omega
  obtain ⟨r,hr,hr2,hrd,hbound⟩ := small_odd_prime_gap_of_four_mod_eight hk hk8 h
  have hrpq : r ∣ p*q := by
    rw [show 4*p*q = 4*(p*q) by ring] at hrd
    rcases hr.dvd_mul.mp hrd with hd | hd
    · have hd' : r ∣ (2:ℕ)^2 := hd
      exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd'))).elim
    · exact hd
  rcases hr.dvd_mul.mp hrpq with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp hd
    subst r
    by_contra! hbad
    have hh := Nat.mul_lt_mul_of_pos_left hbad (show 0 < 4*p by positivity)
    nlinarith only [hbound,hh]
  · have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
    subst r
    have hh := Nat.mul_le_mul_right (4*q) hpq
    exfalso
    have hqq := Nat.mul_le_mul_right q hq1.le
    nlinarith only [hbound,hh,hq1,hqq]

/-- In the semiprime case, the larger prime disappears from the
    predecessor's order; the remaining prime must be 3. -/
theorem four_semiprime_small_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≤ q)
    (h : (4*p*q)^4-1 ∣ 2^(4*p*q)-1) : p = 3 := by
  have hgap := four_semiprime_gap hp hq hp2 hq2 hpq h
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hpqlt : p < q := by omega
  have hk : 1 < 4*p*q := by nlinarith [Nat.mul_le_mul hp1.le hq1.le]
  have hsmall : 4*p*q < (2*q^(0+1))^2 := by
    have hh := Nat.mul_lt_mul_of_pos_right hpqlt hq.pos
    simp only [Nat.zero_add,pow_one]
    nlinarith only [hh]
  have hm : 4*p*q-1 ∣ 2^(4*p)-1 := by
    simpa using (odd_predecessor_individual_reduction (r := 4*p) (p := q)
      (a := 1) (b := 0) hk hq hq2 (by simp) hsmall h)
  have hpk : p ∣ 4*p*q := (dvd_mul_left p 4).trans (dvd_mul_right _ _)
  have hc := coprime_sub_one_of_dvd hk.le hp hpk
  have hg := gcd_mersenne_mod_prime_pow (n := 4*p*q-1) (r := 4) (a := 1) (b := 0)
    (by omega) (by decide) hp (by decide) hc (by simpa using hm)
  let d := (4*p*q-1).gcd 15
  have hg' : d ≡ 4*p*q-1 [MOD p] := by simpa [d] using hg
  have h0 : 4*p*q ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
  have hd : p ∣ d+1 := Nat.modEq_zero_iff_dvd.mp ((hg'.add_right 1).trans
    (by simpa only [Nat.sub_add_cancel hk.le] using h0))
  have hd15 : d ∣ 15 := Nat.gcd_dvd_right _ _
  have hdlt : d < 16 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd15)
  have hp48 := hd.trans (dvd_fifteen_add_one_dvd_forty_eight ⟨d,hdlt⟩ hd15)
  change p ∣ 2^4*3 at hp48
  rcases hp.dvd_mul.mp hp48 with h2 | h3
  · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))).elim
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3

/-- No Hasler solution has exact two-adic valuation two and an odd
    part which is a product of two primes (including a square). -/
theorem no_four_times_two_odd_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≤ q)
    (h : (4*p*q)^4-1 ∣ 2^(4*p*q)-1) : False := by
  have hgap := four_semiprime_gap hp hq hp2 hq2 hpq h
  have hp3 := four_semiprime_small_prime hp hq hp2 hq2 hpq h
  subst p
  have hq13 : 13 ≤ q := by omega
  have hh : (12*q)^4-1 ∣ 2^(12*q)-1 := by simpa using h
  have hk : 1 < 12*q := by omega
  obtain ⟨t,ht⟩ := hq.odd_of_ne_two hq2
  have hk8 : (12*q)%8 = 4 := by rw [ht]; omega
  have hsmall : 12*q < (2*q^(0+1))^2 := by
    simp only [Nat.zero_add,pow_one]
    nlinarith only [Nat.mul_le_mul_right q hq13, hq.pos]
  have hlarge : (12*q)^2 < (4*q^(0+1))^3 := by
    simp only [Nat.zero_add,pow_one]
    have hz := Nat.mul_le_mul_right (q^2) hq13
    nlinarith only [hz,show 0 < q^2 by positivity]
  have hd : (12*q-1)*((12*q)^2+1) ∣ 2^12-1 := by
    simpa using (four_mod_eight_product_reduction (r := 12) (p := q)
      (a := 1) (b := 0) hk hk8 hq hq2 (by simp) hsmall hlarge hh)
  have hdle := Nat.le_of_dvd (by decide : 0 < (2:ℕ)^12-1) hd
  have h1 : 155 ≤ 12*q-1 := by omega
  have h2 : 24337 ≤ (12*q)^2+1 := by
    have hz := pow_le_pow_left' (show 156 ≤ 12*q by omega) 2
    norm_num at hz
    omega
  have hle := Nat.mul_le_mul h1 h2
  norm_num at hdle hle
  omega

/-- Symmetric version with no ordering assumption. -/
theorem no_four_times_semiprime_odd_part {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (h : (4*p*q)^4-1 ∣ 2^(4*p*q)-1) : False := by
  by_cases hpq : p ≤ q
  · exact no_four_times_two_odd_primes hp hq hp2 hq2 hpq h
  · have hh : (4*q*p)^4-1 ∣ 2^(4*q*p)-1 := by
      rwa [show 4*q*p = 4*p*q by ring]
    exact no_four_times_two_odd_primes hq hp hq2 hp2 (by omega) hh

end HaslerPartial

#print axioms HaslerPartial.four_semiprime_gap
#print axioms HaslerPartial.four_semiprime_small_prime
#print axioms HaslerPartial.no_four_times_two_odd_primes
#print axioms HaslerPartial.no_four_times_semiprime_odd_part

namespace HaslerPartial

/-- The larger prime in 8*p*q cannot occur in the predecessor order. -/
theorem eight_semiprime_predecessor_reduction {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hpq : p ≤ q)
    (h : (8*p*q)^4-1 ∣ 2^(8*p*q)-1) : 8*p*q-1 ∣ 2^(8*p)-1 := by
  have hk : 1 < 8*p*q := by
    nlinarith [Nat.mul_le_mul hp.one_lt.le hq.one_lt.le]
  have hn : ¬ q^(0+1) ∣ orderOf (2 : ZMod (8*p*q-1)) := by
    intro hqd
    have hb := odd_prime_power_predecessor_gap_general hk hq hq2
      (by decide : 0 < (0+1:ℕ)) h hqd
    simp only [Nat.zero_add,pow_one] at hb
    have hle := Nat.mul_le_mul_right (8*q) hpq
    have hqq := Nat.mul_le_mul_right q (show 2 ≤ q by exact hq.one_lt)
    nlinarith only [hb,hle,hqq,hq.one_lt]
  simpa using (individual_trim (r := 8*p) (p := q) (a := 1) (b := 0) hq
    (by simp : 8*p*q = (8*p)*q^1) (sub_one_dvd_of_divisibility h) hn)

/-- Only three values remain for the smaller odd prime. -/
theorem eight_semiprime_small_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≤ q)
    (h : (8*p*q)^4-1 ∣ 2^(8*p*q)-1) : p = 3 ∨ p = 13 ∨ p = 43 := by
  have hm := eight_semiprime_predecessor_reduction hp hq hq2 hpq h
  have hk : 1 < 8*p*q := by
    nlinarith [Nat.mul_le_mul hp.one_lt.le hq.one_lt.le]
  have hpk : p ∣ 8*p*q := (dvd_mul_left p 8).trans (dvd_mul_right _ _)
  have hc := coprime_sub_one_of_dvd hk.le hp hpk
  have hg := gcd_mersenne_mod_prime_pow (n := 8*p*q-1) (r := 8) (a := 1) (b := 0)
    (by omega) (by decide) hp (by decide) hc (by simpa using hm)
  let d := (8*p*q-1).gcd 255
  have hg' : d ≡ 8*p*q-1 [MOD p] := by simpa [d] using hg
  have h0 : 8*p*q ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
  have hd : p ∣ d+1 := Nat.modEq_zero_iff_dvd.mp ((hg'.add_right 1).trans
    (by simpa only [Nat.sub_add_cancel hk.le] using h0))
  have hd15 : d ∣ 255 := Nat.gcd_dvd_right _ _
  have hdlt : d < 256 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd15)
  have hprod := hd.trans (dvd_255_add_one ⟨d,hdlt⟩ hd15)
  rcases hp.dvd_mul.mp hprod with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))).elim
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp h))

/-- Exhaustive subset-product check for a list of prime factors, with multiplicity.
    The modular exponentiation is kernel-checked, not an external oracle. -/
private def semiprimeCheck (r d : ℕ) : List ℕ → Bool
  | [] => if (d+1) % (2*r) = r then
      decide (certPow (2 : ZMod ((d+1)^4-1)) 352 (d+1) ≠ 1)
    else true
  | x::xs => semiprimeCheck r d xs && semiprimeCheck r (d*x) xs

private theorem semiprimeCheck_sound (fs : List ℕ)
    (hpr : ∀ x ∈ fs, Nat.Prime x) (r d n : ℕ)
    (hd : n ∣ fs.prod) (hcheck : semiprimeCheck r d fs = true)
    (hmod : (d*n+1) % (2*r) = r) (hsize : d*n+1 < 2^352)
    (hdiv : (d*n+1)^4-1 ∣ 2^(d*n+1)-1) : False := by
  induction fs generalizing d n with
  | nil =>
    have hn : n = 1 := Nat.dvd_one.mp (by simpa using hd)
    rw [hn] at hmod hsize hdiv
    simp only [mul_one] at hmod hsize hdiv
    have hc : certPow (2 : ZMod ((d+1)^4-1)) 352 (d+1) ≠ 1 := by
      simpa [semiprimeCheck, hmod] using hcheck
    exact (certPow_ne_one _ hsize hc) (pow_two_eq_one_of_dvd hdiv)
  | cons x xs ih =>
    have hx : x.Prime := hpr x (by simp)
    have hxs : ∀ y ∈ xs, Nat.Prime y := by
      intro y hy
      exact hpr y (by simp [hy])
    have hc : semiprimeCheck r d xs = true ∧ semiprimeCheck r (d*x) xs = true := by
      simpa [semiprimeCheck] using hcheck
    obtain ⟨u,v,hu,hv,he⟩ := dvd_mul.mp (show n ∣ x*xs.prod from hd)
    rcases (Nat.dvd_prime hx).mp hu with hu | hu
    · have hn : n = v := by simpa [hu] using he
      rw [hn] at hmod hsize hdiv
      exact ih hxs d v hv hc.1 hmod hsize hdiv
    · have hn : n = x*v := by simpa [hu] using he
      rw [hn, ← mul_assoc] at hmod hsize hdiv
      exact ih hxs (d*x) v hv hc.2 hmod hsize hdiv


/-- Instantiate the recursive certificate without dependent ZMod rewrites or
large numeral normalization in the symbolic argument. -/
private theorem semiprimeCheck_exclusion (fs : List ℕ)
    (hpr : ∀ x ∈ fs, Nat.Prime x) (r : ℕ)
    (hprod : fs.prod = 2^r-1) (hpos : 0 < 2^r-1)
    (hbound : 2^r < 2^352) (hcheck : semiprimeCheck r 1 fs = true)
    {k : ℕ} (hk : 1 < k) (hmod : k % (2*r) = r)
    (hd : k-1 ∣ 2^r-1) (h : k^4-1 ∣ 2^k-1) : False := by
  have hd' : k-1 ∣ fs.prod := by rw [hprod]; exact hd
  have hle := Nat.le_of_dvd hpos hd
  have hsize : k < 2^352 := by omega
  have he : 1*(k-1)+1 = k := by omega
  have hm : (1*(k-1)+1) % (2*r) = r := by rwa [he]
  have hs : 1*(k-1)+1 < 2^352 := by rwa [he]
  have hh : (1*(k-1)+1)^4-1 ∣ 2^(1*(k-1)+1)-1 := by rwa [he]
  exact semiprimeCheck_sound fs hpr r 1 (k-1) hd' hcheck hm hs hh


theorem prime_308761441 : Nat.Prime 308761441 := by
  apply lucas_primality 308761441 (17 : ZMod 308761441)
  · exact certPow_eq_one (f := 33) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((((2^5)*3)*5)*13)*49481) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
            subst q
            exact certPow_ne_one (f := 33) _ (by norm_num) (by decide)
          · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
            subst q
            exact certPow_ne_one (f := 33) _ (by norm_num) (by decide)
        · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hd
          subst q
          exact certPow_ne_one (f := 33) _ (by norm_num) (by decide)
      · have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp hd
        subst q
        exact certPow_ne_one (f := 33) _ (by norm_num) (by decide)
    · have he : q = 49481 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 49481)).mp hd
      subst q
      exact certPow_ne_one (f := 33) _ (by norm_num) (by decide)

theorem prime_2099863 : Nat.Prime 2099863 := by
  apply lucas_primality 2099863 (3 : ZMod 2099863)
  · exact certPow_eq_one (f := 26) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2*(3^2))*43)*2713) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hd
          subst q
          exact certPow_ne_one (f := 26) _ (by norm_num) (by decide)
        · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          exact certPow_ne_one (f := 26) _ (by norm_num) (by decide)
      · have he : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)).mp hd
        subst q
        exact certPow_ne_one (f := 26) _ (by norm_num) (by decide)
    · have he : q = 2713 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2713)).mp hd
      subst q
      exact certPow_ne_one (f := 26) _ (by norm_num) (by decide)

theorem prime_3855260977 : Nat.Prime 3855260977 := by
  apply lucas_primality 3855260977 (5 : ZMod 3855260977)
  · exact certPow_eq_one (f := 36) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((((2^4)*3)*7)*43)*266837) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
            subst q
            exact certPow_ne_one (f := 36) _ (by norm_num) (by decide)
          · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
            subst q
            exact certPow_ne_one (f := 36) _ (by norm_num) (by decide)
        · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp hd
          subst q
          exact certPow_ne_one (f := 36) _ (by norm_num) (by decide)
      · have he : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)).mp hd
        subst q
        exact certPow_ne_one (f := 36) _ (by norm_num) (by decide)
    · have he : q = 266837 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 266837)).mp hd
      subst q
      exact certPow_ne_one (f := 36) _ (by norm_num) (by decide)

theorem prime_1759217765581 : Nat.Prime 1759217765581 := by
  apply lucas_primality 1759217765581 (6 : ZMod 1759217765581)
  · exact certPow_eq_one (f := 45) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((((((((2^2)*(3^3))*5)*11)*31)*41)*43)*5419) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · rcases hq.dvd_mul.mp hd with hd | hd
            · rcases hq.dvd_mul.mp hd with hd | hd
              · rcases hq.dvd_mul.mp hd with hd | hd
                · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
                  subst q
                  exact certPow_ne_one (f := 45) _ (by norm_num) (by decide)
                · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
                  subst q
                  exact certPow_ne_one (f := 45) _ (by norm_num) (by decide)
              · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hd
                subst q
                exact certPow_ne_one (f := 45) _ (by norm_num) (by decide)
            · have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp hd
              subst q
              exact certPow_ne_one (f := 45) _ (by norm_num) (by decide)
          · have he : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)).mp hd
            subst q
            exact certPow_ne_one (f := 45) _ (by norm_num) (by decide)
        · have he : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)).mp hd
          subst q
          exact certPow_ne_one (f := 45) _ (by norm_num) (by decide)
      · have he : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)).mp hd
        subst q
        exact certPow_ne_one (f := 45) _ (by norm_num) (by decide)
    · have he : q = 5419 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5419)).mp hd
      subst q
      exact certPow_ne_one (f := 45) _ (by norm_num) (by decide)

theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  apply lucas_primality 2932031007403 (3 : ZMod 2932031007403)
  · exact certPow_eq_one (f := 46) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((((((2*3)*(7^2))*43)*127)*337)*5419) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · rcases hq.dvd_mul.mp hd with hd | hd
            · rcases hq.dvd_mul.mp hd with hd | hd
              · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hd
                subst q
                exact certPow_ne_one (f := 46) _ (by norm_num) (by decide)
              · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
                subst q
                exact certPow_ne_one (f := 46) _ (by norm_num) (by decide)
            · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hd)
              subst q
              exact certPow_ne_one (f := 46) _ (by norm_num) (by decide)
          · have he : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)).mp hd
            subst q
            exact certPow_ne_one (f := 46) _ (by norm_num) (by decide)
        · have he : q = 127 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 127)).mp hd
          subst q
          exact certPow_ne_one (f := 46) _ (by norm_num) (by decide)
      · have he : q = 337 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 337)).mp hd
        subst q
        exact certPow_ne_one (f := 46) _ (by norm_num) (by decide)
    · have he : q = 5419 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5419)).mp hd
      subst q
      exact certPow_ne_one (f := 46) _ (by norm_num) (by decide)

theorem prime_2234417 : Nat.Prime 2234417 := by
  apply lucas_primality 2234417 (3 : ZMod 2234417)
  · exact certPow_eq_one (f := 26) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2^4)*359)*389) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        exact certPow_ne_one (f := 26) _ (by norm_num) (by decide)
      · have he : q = 359 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 359)).mp hd
        subst q
        exact certPow_ne_one (f := 26) _ (by norm_num) (by decide)
    · have he : q = 389 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 389)).mp hd
      subst q
      exact certPow_ne_one (f := 26) _ (by norm_num) (by decide)

theorem prime_17875337 : Nat.Prime 17875337 := by
  apply lucas_primality 17875337 (3 : ZMod 17875337)
  · exact certPow_eq_one (f := 29) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((2^3)*2234417) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      exact certPow_ne_one (f := 29) _ (by norm_num) (by decide)
    · have he : q = 2234417 := (Nat.prime_dvd_prime_iff_eq hq prime_2234417).mp hd
      subst q
      exact certPow_ne_one (f := 29) _ (by norm_num) (by decide)

theorem prime_46571330499581 : Nat.Prime 46571330499581 := by
  apply lucas_primality 46571330499581 (2 : ZMod 46571330499581)
  · exact certPow_eq_one (f := 50) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((((2^2)*5)*130267)*17875337) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          exact certPow_ne_one (f := 50) _ (by norm_num) (by decide)
        · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hd
          subst q
          exact certPow_ne_one (f := 50) _ (by norm_num) (by decide)
      · have he : q = 130267 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 130267)).mp hd
        subst q
        exact certPow_ne_one (f := 50) _ (by norm_num) (by decide)
    · have he : q = 17875337 := (Nat.prime_dvd_prime_iff_eq hq prime_17875337).mp hd
      subst q
      exact certPow_ne_one (f := 50) _ (by norm_num) (by decide)

theorem prime_64082150767423457 : Nat.Prime 64082150767423457 := by
  apply lucas_primality 64082150767423457 (3 : ZMod 64082150767423457)
  · exact certPow_eq_one (f := 60) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((2^5)*43)*46571330499581) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        exact certPow_ne_one (f := 60) _ (by norm_num) (by decide)
      · have he : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)).mp hd
        subst q
        exact certPow_ne_one (f := 60) _ (by norm_num) (by decide)
    · have he : q = 46571330499581 := (Nat.prime_dvd_prime_iff_eq hq prime_46571330499581).mp hd
      subst q
      exact certPow_ne_one (f := 60) _ (by norm_num) (by decide)

theorem prime_219974503780354777 : Nat.Prime 219974503780354777 := by
  apply lucas_primality 219974503780354777 (5 : ZMod 219974503780354777)
  · exact certPow_eq_one (f := 62) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ ((((((((2^3)*3)*53)*79)*263)*419)*2687)*7393) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · rcases hq.dvd_mul.mp hd with hd | hd
            · rcases hq.dvd_mul.mp hd with hd | hd
              · rcases hq.dvd_mul.mp hd with hd | hd
                · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
                  subst q
                  exact certPow_ne_one (f := 62) _ (by norm_num) (by decide)
                · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
                  subst q
                  exact certPow_ne_one (f := 62) _ (by norm_num) (by decide)
              · have he : q = 53 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)).mp hd
                subst q
                exact certPow_ne_one (f := 62) _ (by norm_num) (by decide)
            · have he : q = 79 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79)).mp hd
              subst q
              exact certPow_ne_one (f := 62) _ (by norm_num) (by decide)
          · have he : q = 263 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 263)).mp hd
            subst q
            exact certPow_ne_one (f := 62) _ (by norm_num) (by decide)
        · have he : q = 419 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 419)).mp hd
          subst q
          exact certPow_ne_one (f := 62) _ (by norm_num) (by decide)
      · have he : q = 2687 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2687)).mp hd
        subst q
        exact certPow_ne_one (f := 62) _ (by norm_num) (by decide)
    · have he : q = 7393 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7393)).mp hd
      subst q
      exact certPow_ne_one (f := 62) _ (by norm_num) (by decide)

theorem prime_1425343275103126327372769 : Nat.Prime 1425343275103126327372769 := by
  apply lucas_primality 1425343275103126327372769 (3 : ZMod 1425343275103126327372769)
  · exact certPow_eq_one (f := 85) _ (by norm_num) (by decide)
  · intro q hq hd
    have hd' : q ∣ (((((2^5)*17)*43)*277)*219974503780354777) := hd
    rcases hq.dvd_mul.mp hd' with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
            subst q
            exact certPow_ne_one (f := 85) _ (by norm_num) (by decide)
          · have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp hd
            subst q
            exact certPow_ne_one (f := 85) _ (by norm_num) (by decide)
        · have he : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)).mp hd
          subst q
          exact certPow_ne_one (f := 85) _ (by norm_num) (by decide)
      · have he : q = 277 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 277)).mp hd
        subst q
        exact certPow_ne_one (f := 85) _ (by norm_num) (by decide)
    · have he : q = 219974503780354777 := (Nat.prime_dvd_prime_iff_eq hq prime_219974503780354777).mp hd
      subst q
      exact certPow_ne_one (f := 85) _ (by norm_num) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem semiprimeCheck_3 : semiprimeCheck 24 1 [3, 3, 5, 7, 13, 17, 241] = true := by
  decide

set_option maxRecDepth 40000 in
private theorem semiprimeFactorsPrime_3 : ∀ x ∈ ([3, 3, 5, 7, 13, 17, 241] : List ℕ), Nat.Prime x := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 241)

private theorem semiprimeProduct_3 : ([3, 3, 5, 7, 13, 17, 241] : List ℕ).prod = 2^24-1 := by
  decide

private theorem semiprimeBound_3 : (2:ℕ)^24 < 2^352 := by decide
private theorem semiprimePositive_3 : 0 < (2:ℕ)^24-1 := by decide

set_option maxRecDepth 40000 in
theorem no_eight_semiprime_branch_3 {k : ℕ} (hk : 1 < k)
    (hmod : k % 48 = 24) (hd : k-1 ∣ 2^24-1)
    (h : k^4-1 ∣ 2^k-1) : False := by
  exact semiprimeCheck_exclusion [3, 3, 5, 7, 13, 17, 241] semiprimeFactorsPrime_3 24
    semiprimeProduct_3 semiprimePositive_3 semiprimeBound_3 semiprimeCheck_3
    hk hmod hd h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem semiprimeCheck_13 : semiprimeCheck 104 1 [3, 5, 17, 53, 157, 1613, 2731, 8191, 858001, 308761441] = true := by
  decide

set_option maxRecDepth 40000 in
private theorem semiprimeFactorsPrime_13 : ∀ x ∈ ([3, 5, 17, 53, 157, 1613, 2731, 8191, 858001, 308761441] : List ℕ), Nat.Prime x := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 53)
  · exact (by norm_num : Nat.Prime 157)
  · exact (by norm_num : Nat.Prime 1613)
  · exact (by norm_num : Nat.Prime 2731)
  · exact (by norm_num : Nat.Prime 8191)
  · exact (by norm_num : Nat.Prime 858001)
  · exact prime_308761441

private theorem semiprimeProduct_13 : ([3, 5, 17, 53, 157, 1613, 2731, 8191, 858001, 308761441] : List ℕ).prod = 2^104-1 := by
  decide

private theorem semiprimeBound_13 : (2:ℕ)^104 < 2^352 := by decide
private theorem semiprimePositive_13 : 0 < (2:ℕ)^104-1 := by decide

set_option maxRecDepth 40000 in
theorem no_eight_semiprime_branch_13 {k : ℕ} (hk : 1 < k)
    (hmod : k % 208 = 104) (hd : k-1 ∣ 2^104-1)
    (h : k^4-1 ∣ 2^k-1) : False := by
  exact semiprimeCheck_exclusion [3, 5, 17, 53, 157, 1613, 2731, 8191, 858001, 308761441] semiprimeFactorsPrime_13 104
    semiprimeProduct_13 semiprimePositive_13 semiprimeBound_13 semiprimeCheck_13
    hk hmod hd h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem semiprimeCheck_43 : semiprimeCheck 344 1 [3, 5, 17, 173, 431, 9719, 101653, 500177, 2099863, 3855260977, 1759217765581, 2932031007403, 64082150767423457, 1425343275103126327372769] = true := by
  decide

set_option maxRecDepth 40000 in
private theorem semiprimeFactorsPrime_43 : ∀ x ∈ ([3, 5, 17, 173, 431, 9719, 101653, 500177, 2099863, 3855260977, 1759217765581, 2932031007403, 64082150767423457, 1425343275103126327372769] : List ℕ), Nat.Prime x := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 173)
  · exact (by norm_num : Nat.Prime 431)
  · exact (by norm_num : Nat.Prime 9719)
  · exact (by norm_num : Nat.Prime 101653)
  · exact (by norm_num : Nat.Prime 500177)
  · exact prime_2099863
  · exact prime_3855260977
  · exact prime_1759217765581
  · exact prime_2932031007403
  · exact prime_64082150767423457
  · exact prime_1425343275103126327372769

private theorem semiprimeProduct_43 : ([3, 5, 17, 173, 431, 9719, 101653, 500177, 2099863, 3855260977, 1759217765581, 2932031007403, 64082150767423457, 1425343275103126327372769] : List ℕ).prod = 2^344-1 := by
  decide

private theorem semiprimeBound_43 : (2:ℕ)^344 < 2^352 := by decide
private theorem semiprimePositive_43 : 0 < (2:ℕ)^344-1 := by decide

set_option maxRecDepth 40000 in
theorem no_eight_semiprime_branch_43 {k : ℕ} (hk : 1 < k)
    (hmod : k % 688 = 344) (hd : k-1 ∣ 2^344-1)
    (h : k^4-1 ∣ 2^k-1) : False := by
  exact semiprimeCheck_exclusion [3, 5, 17, 173, 431, 9719, 101653, 500177, 2099863, 3855260977, 1759217765581, 2932031007403, 64082150767423457, 1425343275103126327372769] semiprimeFactorsPrime_43 344
    semiprimeProduct_43 semiprimePositive_43 semiprimeBound_43 semiprimeCheck_43
    hk hmod hd h

/-- No Hasler solution has odd part consisting of two primes and v₂(k)=3. -/
theorem no_eight_times_two_odd_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≤ q)
    (h : (8*p*q)^4-1 ∣ 2^(8*p*q)-1) : False := by
  have hd := eight_semiprime_predecessor_reduction hp hq hq2 hpq h
  have hk : 1 < 8*p*q := by nlinarith [Nat.mul_le_mul hp.one_lt.le hq.one_lt.le]
  obtain ⟨t,ht⟩ := hq.odd_of_ne_two hq2
  rcases eight_semiprime_small_prime hp hq hp2 hq2 hpq h with rfl | rfl | rfl
  · exact no_eight_semiprime_branch_3 hk (by rw [ht]; omega) hd h
  · exact no_eight_semiprime_branch_13 hk (by rw [ht]; omega) hd h
  · exact no_eight_semiprime_branch_43 hk (by rw [ht]; omega) hd h

theorem no_eight_times_semiprime_odd_part {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (h : (8*p*q)^4-1 ∣ 2^(8*p*q)-1) : False := by
  by_cases hpq : p ≤ q
  · exact no_eight_times_two_odd_primes hp hq hp2 hq2 hpq h
  · have hh : (8*q*p)^4-1 ∣ 2^(8*q*p)-1 := by
      rwa [show 8*q*p = 8*p*q by ring]
    exact no_eight_times_two_odd_primes hq hp hq2 hp2 (by omega) hh

end HaslerPartial

#print axioms HaslerPartial.eight_semiprime_predecessor_reduction
#print axioms HaslerPartial.eight_semiprime_small_prime
#print axioms HaslerPartial.prime_308761441
#print axioms HaslerPartial.prime_2099863
#print axioms HaslerPartial.prime_3855260977
#print axioms HaslerPartial.prime_1759217765581
#print axioms HaslerPartial.prime_2932031007403
#print axioms HaslerPartial.prime_2234417
#print axioms HaslerPartial.prime_17875337
#print axioms HaslerPartial.prime_46571330499581
#print axioms HaslerPartial.prime_64082150767423457
#print axioms HaslerPartial.prime_219974503780354777
#print axioms HaslerPartial.prime_1425343275103126327372769
#print axioms HaslerPartial.no_eight_semiprime_branch_3
#print axioms HaslerPartial.no_eight_semiprime_branch_13
#print axioms HaslerPartial.no_eight_semiprime_branch_43
#print axioms HaslerPartial.no_eight_times_two_odd_primes
#print axioms HaslerPartial.no_eight_times_semiprime_odd_part

namespace HaslerPartial

/-- An odd prime in the predecessor order supplies a prime factor
    congruent to one modulo twice that prime. -/
private theorem predecessor_order_linear_witness {k p : ℕ} (hk : 1 < k)
    (hp : p.Prime) (hp2 : p ≠ 2) (h : k^4-1 ∣ 2^k-1)
    (ho : p ∣ orderOf (2 : ZMod (k-1))) :
    ∃ s : ℕ, s.Prime ∧ s ∣ k-1 ∧ 2*p ∣ s-1 := by
  have hc : (k-1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨s,hs,hsd,hso⟩ := prime_order_witness (by omega : 0 < k) hc
    (sub_one_dvd_of_divisibility h) hp (by decide : 0 < (1:ℕ)) (by simpa using ho)
  let : Fact s.Prime := ⟨hs⟩
  have hpow := pow_two_eq_one_of_dvd (hsd.trans (sub_one_dvd_of_divisibility h))
  have hne : (2 : ZMod s) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hs2 : s ≠ 2 := by
    intro hh
    subst s
    exact hne (ZMod.natCast_self 2)
  have hpd : p ∣ s-1 := (show p ∣ orderOf (2 : ZMod s) from by simpa using hso).trans
    (ZMod.orderOf_dvd_card_sub_one hne)
  have hc2 : (2:ℕ).Coprime p := by
    simpa using (parity_coprime_two_power (e := 1) hp hp2)
  exact ⟨s,hs,hsd,hc2.mul_dvd_of_dvd_of_dvd (parity_two_dvd_prime_sub_one hs hs2) hpd⟩

/-- Two distinct sufficiently large odd primes cannot both occur in the
    predecessor order when the two-adic part is 16. -/
theorem sixteen_semiprime_order_separation {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q)
    (h : (16*p*q)^4-1 ∣ 2^(16*p*q)-1) :
    ¬ (p ∣ orderOf (2 : ZMod (16*p*q-1)) ∧ q ∣ orderOf (2 : ZMod (16*p*q-1))) := by
  intro ⟨hpo,hqo⟩
  have hq5 : 5 ≤ q := by omega
  have hpq25 : 25 ≤ p*q := by
    exact Nat.mul_le_mul hp5 hq5
  have hk : 1 < 16*p*q := by nlinarith only [hpq25]
  obtain ⟨s,hs,hsd,hsp⟩ := predecessor_order_linear_witness hk hp (by omega) h hpo
  obtain ⟨t,ht,htd,htq⟩ := predecessor_order_linear_witness hk hq (by omega) h hqo
  have hpqc : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    exact (ne_of_lt hpq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
  have hst : s ≠ t := by
    intro he
    subst t
    have hps : p ∣ s-1 := (dvd_mul_left p 2).trans hsp
    have hqs : q ∣ s-1 := (dvd_mul_left q 2).trans htq
    have hd := hpqc.mul_dvd_of_dvd_of_dvd hps hqs
    have hdk : p*q ∣ 16*p*q := ⟨16,by ring⟩
    have hb := square_le_of_dvd_sub_one hk hs.one_lt hsd hdk hd
    have hh := Nat.mul_le_mul_right (p*q) hpq25
    nlinarith only [hb,hh,hpq25]
  have hsc : s.Coprime t := hs.coprime_iff_not_dvd.mpr (by
    intro hd
    exact hst ((Nat.prime_dvd_prime_iff_eq hs ht).mp hd))
  obtain ⟨c,hc⟩ := hsc.mul_dvd_of_dvd_of_dvd hsd htd
  obtain ⟨u,hu⟩ := hsp
  obtain ⟨v,hv⟩ := htq
  have hse : s = 2*p*u+1 := by have := hs.one_lt; omega
  have hte : t = 2*q*v+1 := by have := ht.one_lt; omega
  have hu1 : 1 ≤ u := by
    by_contra! hh
    have he : u = 0 := by omega
    simp [he] at hse
    have := hs.one_lt
    omega
  have hv1 : 1 ≤ v := by
    by_contra! hh
    have he : v = 0 := by omega
    simp [he] at hte
    have := ht.one_lt
    omega
  have hc1 : 1 ≤ c := by
    by_contra! hh
    have he : c = 0 := by omega
    simp [he] at hc
    omega
  have hbal : 16*p*q = 4*(p*q)*(u*v*c)+2*p*(u*c)+2*q*(v*c)+c+1 := by
    calc
      16*p*q = s*t*c+1 := by omega
      _ = _ := by rw [hse,hte]; ring
  have hprod : u*v*c ≤ 3 := by
    by_contra! hh
    have hm := Nat.mul_le_mul_left (4*(p*q)) (show 4 ≤ u*v*c by omega)
    have hl : 4*(p*q)*(u*v*c)+1 ≤ 16*p*q := by omega
    nlinarith only [hl,hm]
  have huc : u*c ≤ u*v*c := by
    exact Nat.mul_le_mul_right c (by simpa using Nat.mul_le_mul_left u hv1)
  have hvc : v*c ≤ u*v*c := by
    exact Nat.mul_le_mul_right c (by simpa using Nat.mul_le_mul_right v hu1)
  have hcuv : c ≤ u*v*c := by
    have h1 : 1 ≤ u*v := by simpa using Nat.mul_le_mul hu1 hv1
    simpa using Nat.mul_le_mul_right c h1
  have hM := Nat.mul_le_mul_left (4*(p*q)) hprod
  have hU := Nat.mul_le_mul_left (2*p) (show u*c ≤ 3 by omega)
  have hV := Nat.mul_le_mul_left (2*q) (show v*c ≤ 3 by omega)
  have hpq5 := Nat.mul_le_mul_right q hp5
  have hqp5 := Nat.mul_le_mul_left p hq5
  nlinarith only [hbal,hM,hU,hV,hcuv,hprod,hpq5,hqp5,hpq25]

/-- A uniform gcd restriction when the larger prime is removed from the
    predecessor exponent. This does not require factoring 2^(r*p)-1. -/
theorem semiprime_trim_gcd {r p q : ℕ} (hr : 0 < r) (hp : p.Prime) (hq : q.Prime)
    (h : (r*p*q)^4-1 ∣ 2^(r*p*q)-1)
    (hno : ¬ q ∣ orderOf (2 : ZMod (r*p*q-1))) :
    p ∣ (r*p*q-1).gcd (2^r-1)+1 := by
  have hk : 1 < r*p*q := by
    have h1 := Nat.mul_le_mul (show 1 ≤ r by omega) hp.two_le
    have h2 := Nat.mul_le_mul h1 hq.two_le
    simp only [one_mul] at h2
    omega
  have hm : r*p*q-1 ∣ 2^(r*p)-1 := by
    simpa using (individual_trim (r := r*p) (p := q) (a := 1) (b := 0) hq
      (by simp : r*p*q = (r*p)*q^1) (sub_one_dvd_of_divisibility h)
      (by simpa using hno))
  have hpk : p ∣ r*p*q := (dvd_mul_left p r).trans (dvd_mul_right _ _)
  have hc := coprime_sub_one_of_dvd hk.le hp hpk
  have hg := gcd_mersenne_mod_prime_pow (n := r*p*q-1) (r := r) (a := 1) (b := 0)
    (by omega) hr.ne' hp (by decide) hc (by simpa using hm)
  have hg' : (r*p*q-1).gcd (2^r-1) ≡ r*p*q-1 [MOD p] := by simpa using hg
  have h0 : r*p*q ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
  exact Nat.modEq_zero_iff_dvd.mp ((hg'.add_right 1).trans
    (by simpa only [Nat.sub_add_cancel hk.le] using h0))

/-- The finite set of primes dividing d+1 for d a divisor of 65535. -/
private theorem sixteen_gcd_prime_candidates {p d : ℕ} (hp : p.Prime)
    (hd : d ∣ 65535) (hpd : p ∣ d+1) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 43 ∨ p = 113 ∨ p = 193 ∨ p = 241 ∨ p = 331 ∨ p = 643 := by
  have hprod := hpd.trans (sixteen_divisor_certificate hd)
  rcases hp.dvd_mul.mp hprod with hprod | hlast
  · rcases hp.dvd_mul.mp hprod with hprod | hlast
    · rcases hp.dvd_mul.mp hprod with hprod | hlast
      · rcases hp.dvd_mul.mp hprod with hprod | hlast
        · rcases hp.dvd_mul.mp hprod with hprod | hlast
          · rcases hp.dvd_mul.mp hprod with hprod | hlast
            · rcases hp.dvd_mul.mp hprod with hprod | hlast
              · rcases hp.dvd_mul.mp hprod with hprod | hlast
                · rcases hp.dvd_mul.mp hprod with hprod | hlast
                  · rcases hp.dvd_mul.mp hprod with hprod | hlast
                    · rcases hp.dvd_mul.mp hprod with hprod | hlast
                      · rcases hp.dvd_mul.mp hprod with hprod | hlast
                        · rcases hp.dvd_mul.mp hprod with hprod | hlast
                          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hprod))
                          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow hlast)))
                        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hlast)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp hlast))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp hlast)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp hlast))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp hlast)))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29)).mp hlast))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp hlast)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 113)).mp hlast))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 193)).mp hlast)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 241)).mp hlast))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 331)).mp hlast)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 643)).mp hlast)))))))))))))

/-- For k=16*p*q with distinct ordered odd primes, at least one of the
    primes belongs to a fixed finite set (unless the smaller is 3).
    In particular the smaller prime is at most 643. -/
theorem sixteen_semiprime_small_prime_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≤ q)
    (h : (16*p*q)^4-1 ∣ 2^(16*p*q)-1) : p ≤ 643 := by
  by_cases he : p = q
  · subst q
    have hh : (16*p^2)^4-1 ∣ 2^(16*p^2)-1 := by simpa [pow_two, mul_assoc] using h
    have hf := sixteen_prime_power_refined hp hp2 (by decide : 0 < (2:ℕ)) hh
    omega
  · by_contra! hlarge
    have hsep := sixteen_semiprime_order_separation hp hq (by omega) (by omega : p < q) h
    by_cases hqo : q ∣ orderOf (2 : ZMod (16*p*q-1))
    · have hpo : ¬ p ∣ orderOf (2 : ZMod (16*p*q-1)) := fun hpord => hsep ⟨hpord,hqo⟩
      have hh : (16*q*p)^4-1 ∣ 2^(16*q*p)-1 := by
        rwa [show 16*q*p = 16*p*q by ring]
      have hno : ¬ p ∣ orderOf (2 : ZMod (16*q*p-1)) := by
        rwa [show 16*q*p = 16*p*q by ring]
      have hg := semiprime_trim_gcd (by decide : 0 < (16:ℕ)) hq hp hh hno
      have hcand := sixteen_gcd_prime_candidates hq
        (Nat.gcd_dvd_right (16*q*p-1) 65535) (by simpa using hg)
      rcases hcand with hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' <;> omega
    · have hg := semiprime_trim_gcd (by decide : 0 < (16:ℕ)) hp hq h hqo
      have hcand := sixteen_gcd_prime_candidates hp
        (Nat.gcd_dvd_right (16*p*q-1) 65535) (by simpa using hg)
      rcases hcand with hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' | hp' <;> omega

/-- The semiprime family at two-adic part 16 reduces to a finite search:
    either q is small, or the predecessor divides a Mersenne number with
    exponent at most 16*643. -/
theorem sixteen_semiprime_finite_reduction {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≤ q)
    (h : (16*p*q)^4-1 ∣ 2^(16*p*q)-1) :
    p ≤ 643 ∧ (q ≤ 857 ∨ 16*p*q-1 ∣ 2^(16*p)-1) := by
  have hpbound := sixteen_semiprime_small_prime_bound hp hq hp2 hq2 hpq h
  refine ⟨hpbound, ?_⟩
  by_cases hsmall : q ≤ 857
  · exact Or.inl hsmall
  · right
    have hk : 1 < 16*p*q := by
      nlinarith [Nat.mul_le_mul hp.two_le hq.two_le]
    have hn : ¬ q^(0+1) ∣ orderOf (2 : ZMod (16*p*q-1)) := by
      intro hqd
      have hb := odd_prime_power_predecessor_gap_general hk hq hq2
        (by decide : 0 < (0+1:ℕ)) h hqd
      simp only [Nat.zero_add,pow_one] at hb
      have hle := Nat.mul_le_mul_right q hpbound
      have hqle := Nat.mul_le_mul_right q (show 858 ≤ q by omega)
      nlinarith only [hb,hle,hqle,hq.pos]
    simpa using (individual_trim (r := 16*p) (p := q) (a := 1) (b := 0) hq
      (by simp : 16*p*q = (16*p)*q^1) (sub_one_dvd_of_divisibility h) hn)

end HaslerPartial

#print axioms HaslerPartial.sixteen_semiprime_order_separation
#print axioms HaslerPartial.semiprime_trim_gcd
#print axioms HaslerPartial.sixteen_semiprime_small_prime_bound

#print axioms HaslerPartial.sixteen_semiprime_finite_reduction

namespace HaslerPartial

private theorem divisors65535_cases {d : ℕ} (hd : d ∣ 65535) :
    d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15 ∨ d = 17 ∨ d = 51 ∨ d = 85 ∨ d = 255 ∨
    d = 257 ∨ d = 771 ∨ d = 1285 ∨ d = 3855 ∨ d = 4369 ∨ d = 13107 ∨
    d = 21845 ∨ d = 65535 := by
  have hd' : d ∣ (3*5)*(17*257) := hd
  obtain ⟨u,v,hu,hv,rfl⟩ := dvd_mul.mp hd'
  obtain ⟨a,b,ha,hb,rfl⟩ := dvd_mul.mp hu
  obtain ⟨c,e,hc,he,rfl⟩ := dvd_mul.mp hv
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 257)).mp he with rfl | rfl <;> decide

set_option maxHeartbeats 12000000 in
/-- Three small Mersenne gcds force a much shorter candidate list. -/
private theorem sixteen_three_gcd_filter {p d e f : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hd : d ∣ 65535) (he : e ∣ 65535) (hf : f ∣ 65535)
    (hpd : p ∣ d+1) (hpe : e ≡ 1 [MOD p]) (hpf : f ≡ 1 [MOD p])
    (hde : d*e ∣ 65535) (hthree : 3 ∣ d*e)
    (hfive : p = 5 ∨ 5 ∣ d*e*f) : p = 241 := by
  rcases sixteen_gcd_prime_candidates hp hd hpd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | contradiction | rfl | skip
  all_goals
    rcases divisors65535_cases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> norm_num at hpd
  all_goals
    rcases divisors65535_cases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> norm_num [Nat.ModEq] at hpe
  all_goals try norm_num at hde
  all_goals try norm_num at hthree
  all_goals
    rcases divisors65535_cases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> norm_num [Nat.ModEq] at hpf
  all_goals norm_num at hfive

private theorem large_prime_gcd65535 {n : ℕ} (hn : n.Prime) (hlarge : 65535 < n) :
    n.gcd 65535 = 1 := by
  rcases (Nat.dvd_prime hn).mp (Nat.gcd_dvd_left n 65535) with he | he
  · exact he
  · have hd : n ∣ 65535 := he ▸ Nat.gcd_dvd_right n 65535
    have := Nat.le_of_dvd (by decide : 0 < (65535:ℕ)) hd
    omega

private theorem sixteen_gcd_plus_of_trim {n p : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hc : n.Coprime p) (hnmod : n ≡ 1 [MOD p])
    (htrim : n ∣ 2^(16*p)-1) : n.gcd 65535 ≡ 1 [MOD p] := by
  have hg := gcd_mersenne_mod_prime_pow (n := n) (r := 16) (a := 1) (b := 0)
    hn.ne' (by decide) hp (by decide) hc (by simpa using htrim)
  exact (show n.gcd 65535 ≡ n [MOD p] from by simpa using hg).trans hnmod

private theorem no_small_prime_in_semiprime {p q s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : s.Prime) (hs16 : ¬ s ∣ 16) (hsp : s ≠ p) (hsq : s ≠ q) :
    ¬ s ∣ 16*p*q := by
  intro hd
  rcases hs.dvd_mul.mp hd with hd | hd
  · rcases hs.dvd_mul.mp hd with hd | hd
    · exact hs16 hd
    · exact hsp ((Nat.prime_dvd_prime_iff_eq hs hp).mp hd)
  · exact hsq ((Nat.prime_dvd_prime_iff_eq hs hq).mp hd)

/-- Large q leaves only the smaller primes 3 and 241. -/
theorem sixteen_semiprime_large_q_two_candidates {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≤ q) (hql : 1653796 < q)
    (h : (16*p*q)^4-1 ∣ 2^(16*p*q)-1) : p = 3 ∨ p = 241 := by
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  right
  let k := 16*p*q
  have hpbound := sixteen_semiprime_small_prime_bound hp hq hp2 hq2 hpq h
  have hk : 1 < k := by dsimp [k]; nlinarith [Nat.mul_le_mul hp.two_le hq.two_le]
  have hkbig : 65535 < k := by
    dsimp [k]
    have hm := Nat.mul_le_mul_right q (show 1 ≤ 16*p by nlinarith [hp.two_le])
    simp only [one_mul] at hm
    omega
  have h4p : 4*p < q := by omega
  have hp2bound := Nat.mul_le_mul hpbound hpbound
  have h4pp : 4*p*p < q := by nlinarith only [hp2bound,hql]
  have hsmall : k < (2*q^(0+1))^2 := by
    simp only [Nat.zero_add,pow_one]
    dsimp [k]
    have hm := Nat.mul_lt_mul_of_pos_right h4p hq.pos
    nlinarith only [hm]
  have hlarge : k^2 < (4*q^(0+1))^3 := by
    simp only [Nat.zero_add,pow_one]
    dsimp [k]
    have hm := Nat.mul_lt_mul_of_pos_right h4pp (show 0 < q*q by positivity)
    nlinarith only [hm]
  have hpk : p ∣ k := (dvd_mul_left p 16).trans (dvd_mul_right _ _)
  have hz : k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
  have hkr : k = (16*p)*q^1 := by simp [k]
  have hm : k-1 ∣ 2^(16*p)-1 := by
    rcases (sixteen_semiprime_finite_reduction hp hq hp2 hq2 hpq h).2 with hh | hh
    · omega
    · exact hh
  let d := (k-1).gcd 65535
  let e := (k+1).gcd 65535
  let f := (k^2+1).gcd 65535
  have hg := gcd_mersenne_mod_prime_pow (n := k-1) (r := 16) (a := 1) (b := 0)
    (by omega) (by decide) hp (by decide) (coprime_sub_one_of_dvd hk.le hp hpk) (by simpa using hm)
  have hg' : d ≡ k-1 [MOD p] := by simpa [d] using hg
  have hpd : p ∣ d+1 := Nat.modEq_zero_iff_dvd.mp ((hg'.add_right 1).trans
    (by simpa only [Nat.sub_add_cancel hk.le] using hz))
  have hpe : e ≡ 1 [MOD p] := by
    by_cases hprime : (k+1).Prime
    · change (k+1).gcd 65535 ≡ 1 [MOD p]
      rw [large_prime_gcd65535 hprime (by omega)]
    · have ht := odd_successor_individual_reduction (a := 1) (b := 0) hk hq hq2 hkr hsmall hprime h
      exact sixteen_gcd_plus_of_trim hp (by omega) (eight_coprime_plus hp hpk)
        (by simpa using hz.add_right 1) (by simpa using ht)
  have hpf : f ≡ 1 [MOD p] := by
    by_cases hprime : (k^2+1).Prime
    · change (k^2+1).gcd 65535 ≡ 1 [MOD p]
      have hbig : 65535 < k^2+1 := by nlinarith only [hkbig, hk, Nat.mul_le_mul_left k hk.le]
      rw [large_prime_gcd65535 hprime hbig]
    · have ht := odd_square_successor_individual_reduction (a := 1) (b := 0) hk hq hq2 hkr hlarge hprime h
      exact sixteen_gcd_plus_of_trim hp (by positivity)
        (eight_coprime_plus hp (hpk.trans (dvd_pow_self k (by decide : 2 ≠ 0))))
        (by simpa using (hz.pow 2).add_right 1) (by simpa using ht)
  have hd : d ∣ 65535 := Nat.gcd_dvd_right _ _
  have he : e ∣ 65535 := Nat.gcd_dvd_right _ _
  have hf : f ∣ 65535 := Nat.gcd_dvd_right _ _
  have hco : d.Coprime e := by
    by_contra hc
    obtain ⟨s,hs,hsd,hse⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hsm : s ∣ k-1 := hsd.trans (Nat.gcd_dvd_left _ _)
    have hsp : s ∣ k+1 := hse.trans (Nat.gcd_dvd_left _ _)
    have hm' : 1 ≡ k [MOD s] := Nat.modEq_of_dvd' hk.le hsm
    have hs2 : s ∣ 2 := Nat.modEq_zero_iff_dvd.mp ((hm'.add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr hsp))
    have hs' := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp hs2
    subst s
    exact (by decide : ¬ 2 ∣ 65535) (hsd.trans hd)
  have hde := hco.mul_dvd_of_dvd_of_dvd hd he
  have h3nd : ¬ 3 ∣ k := no_small_prime_in_semiprime hp hq (by decide : Nat.Prime 3)
    (by decide) (Ne.symm hp3) (by omega)
  have h3mod : k%3 ≠ 0 := fun hh => h3nd (Nat.dvd_of_mod_eq_zero hh)
  have hthree : 3 ∣ d*e := by
    have hr : k%3 = 1 ∨ k%3 = 2 := by omega
    rcases hr with hr | hr
    · have hh : 3 ∣ k-1 := by omega
      exact (Nat.dvd_gcd hh (by decide : 3 ∣ 65535) : 3 ∣ d).trans (dvd_mul_right _ _)
    · have hh : 3 ∣ k+1 := by omega
      exact (Nat.dvd_gcd hh (by decide : 3 ∣ 65535) : 3 ∣ e).trans (dvd_mul_left _ _)
  have hfive : p = 5 ∨ 5 ∣ d*e*f := by
    by_cases hp5 : p = 5
    · exact Or.inl hp5
    right
    have h5nd : ¬ 5 ∣ k := no_small_prime_in_semiprime hp hq (by decide : Nat.Prime 5)
      (by decide) (Ne.symm hp5) (by omega)
    have h5mod : k%5 ≠ 0 := fun hh => h5nd (Nat.dvd_of_mod_eq_zero hh)
    have hr : k%5 = 1 ∨ k%5 = 4 ∨ k%5 = 2 ∨ k%5 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have hh : 5 ∣ k-1 := by omega
      exact ((Nat.dvd_gcd hh (by decide : 5 ∣ 65535) : 5 ∣ d).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    · have hh : 5 ∣ k+1 := by omega
      exact ((Nat.dvd_gcd hh (by decide : 5 ∣ 65535) : 5 ∣ e).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    · have hmod : k ≡ 2 [MOD 5] := by simpa [Nat.ModEq] using hr
      have hh : 5 ∣ k^2+1 := Nat.modEq_zero_iff_dvd.mp
        (((hmod.pow 2).add_right 1).trans (by decide : (2:ℕ)^2+1 ≡ 0 [MOD 5]))
      exact (Nat.dvd_gcd hh (by decide : 5 ∣ 65535) : 5 ∣ f).trans (dvd_mul_left _ _)
    · have hmod : k ≡ 3 [MOD 5] := by simpa [Nat.ModEq] using hr
      have hh : 5 ∣ k^2+1 := Nat.modEq_zero_iff_dvd.mp
        (((hmod.pow 2).add_right 1).trans (by decide : (3:ℕ)^2+1 ≡ 0 [MOD 5]))
      exact (Nat.dvd_gcd hh (by decide : 5 ∣ 65535) : 5 ∣ f).trans (dvd_mul_left _ _)
  exact sixteen_three_gcd_filter hp hp2 hp3 hd he hf hpd hpe hpf hde hthree hfive

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem semiprimeCheck_48 : semiprimeCheck 48 1 [3,3,5,7,13,17,97,241,257,673] = true := by decide

private theorem semiprimeFactorsPrime_48 : ∀ x ∈ ([3,3,5,7,13,17,97,241,257,673] : List ℕ), Nat.Prime x := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The remaining branch p=3 cannot occur when q has been trimmed. -/
theorem no_sixteen_semiprime_branch_3 {k : ℕ} (hk : 1 < k)
    (hmod : k % 96 = 48) (hd : k-1 ∣ 2^48-1) (h : k^4-1 ∣ 2^k-1) : False := by
  exact semiprimeCheck_exclusion [3,3,5,7,13,17,97,241,257,673] semiprimeFactorsPrime_48 48
    (by decide) (by decide) (by decide) semiprimeCheck_48 hk hmod hd h

/-- Above the explicit q threshold, only p=241 remains. -/
theorem sixteen_semiprime_large_q_prime_241 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≤ q) (hql : 1653796 < q)
    (h : (16*p*q)^4-1 ∣ 2^(16*p*q)-1) : p = 241 := by
  rcases sixteen_semiprime_large_q_two_candidates hp hq hp2 hq2 hpq hql h with rfl | hh
  · exfalso
    have hk : 1 < 16*3*q := by omega
    have hm : 16*3*q-1 ∣ 2^48-1 := by
      rcases (sixteen_semiprime_finite_reduction hp hq hp2 hq2 hpq h).2 with hh | hh
      · omega
      · exact hh
    obtain ⟨t,ht⟩ := hq.odd_of_ne_two hq2
    exact no_sixteen_semiprime_branch_3 hk (by rw [ht]; omega) hm h
  · exact hh

end HaslerPartial

#print axioms HaslerPartial.sixteen_semiprime_large_q_two_candidates
#print axioms HaslerPartial.no_sixteen_semiprime_branch_3
#print axioms HaslerPartial.sixteen_semiprime_large_q_prime_241


namespace HaslerPartial

private theorem divisor65535_241_exact {d : ℕ} (hd : d ∣ 65535)
    (hp : 241 ∣ d+1) : d = 3855 := by
  rcases divisors65535_cases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp <;> rfl

/-- For the branch p=241 the predecessor gcd is determined exactly as soon
    as the larger prime exceeds 322. -/
theorem sixteen_241_semiprime_predecessor_gcd {q : ℕ} (hq : q.Prime)
    (hqbig : 322 < q) (h : (3856*q)^4-1 ∣ 2^(3856*q)-1) :
    (3856*q-1).gcd 65535 = 3855 := by
  have hk : 1 < 3856*q := by omega
  have hn : ¬ q ∣ orderOf (2 : ZMod (3856*q-1)) := by
    intro hqo
    have hb := odd_prime_power_predecessor_gap_general (p := q) (e := 1) hk hq
      (by omega) (by decide) h (by simpa using hqo)
    simp only [pow_one] at hb
    have hm := Nat.mul_le_mul_right q (show 323 ≤ q by omega)
    nlinarith only [hb,hm,hq.pos]
  have hg := semiprime_trim_gcd (r := 16) (p := 241) (q := q)
    (by decide) (by decide) hq h hn
  exact divisor65535_241_exact (Nat.gcd_dvd_right _ _) hg

/-- In the same branch the second prime belongs to a single progression. -/
theorem sixteen_241_semiprime_progression {q : ℕ} (hq : q.Prime)
    (hqbig : 322 < q) (h : (3856*q)^4-1 ∣ 2^(3856*q)-1) :
    ∃ t : ℕ, 0 < t ∧ q = 7710*t+1 := by
  have hg := sixteen_241_semiprime_predecessor_gcd hq hqbig h
  have hd : 3855 ∣ 3856*q-1 := by
    rw [← hg]
    exact Nat.gcd_dvd_left _ _
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
  have hqu : q ≤ u := by omega
  have hpar : (u-q)%2 = 0 := by omega
  have hqt : q = 7710*((u-q)/2)+1 := by omega
  exact ⟨(u-q)/2, by omega, hqt⟩

/-- A short binary modular certificate for a closed exponent. -/
private theorem no_hasler_cert40 {k : ℕ} (hk : k < 2^40)
    (hc : certPow (2 : ZMod (k^4-1)) 40 k ≠ 1)
    (h : k^4-1 ∣ 2^k-1) : False :=
  (certPow_ne_one _ hk hc) (pow_two_eq_one_of_dvd h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_small_241_264 {q : ℕ} (hlo : 241 ≤ q) (hhi : q ≤ 264)
    (h : (3856*q)^4-1 ∣ 2^(3856*q)-1) : False := by
  interval_cases q <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_small_265_288 {q : ℕ} (hlo : 265 ≤ q) (hhi : q ≤ 288)
    (h : (3856*q)^4-1 ∣ 2^(3856*q)-1) : False := by
  interval_cases q <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_small_289_312 {q : ℕ} (hlo : 289 ≤ q) (hhi : q ≤ 312)
    (h : (3856*q)^4-1 ∣ 2^(3856*q)-1) : False := by
  interval_cases q <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_small_313_322 {q : ℕ} (hlo : 313 ≤ q) (hhi : q ≤ 322)
    (h : (3856*q)^4-1 ∣ 2^(3856*q)-1) : False := by
  interval_cases q <;> exact no_hasler_cert40 (by decide) (by decide) h

private theorem branch241_small_all {q : ℕ} (hlo : 241 ≤ q) (hhi : q ≤ 322)
    (h : (3856*q)^4-1 ∣ 2^(3856*q)-1) : False := by
  by_cases hb264 : q ≤ 264
  · exact branch241_small_241_264 (by omega) hb264 h
  by_cases hb288 : q ≤ 288
  · exact branch241_small_265_288 (by omega) hb288 h
  by_cases hb312 : q ≤ 312
  · exact branch241_small_289_312 (by omega) hb312 h
  exact branch241_small_313_322 (by omega) hhi h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_progression_1_24 {t : ℕ} (hlo : 1 ≤ t) (hhi : t ≤ 24)
    (h : (3856*(7710*t+1))^4-1 ∣ 2^(3856*(7710*t+1))-1) : False := by
  interval_cases t <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_progression_25_48 {t : ℕ} (hlo : 25 ≤ t) (hhi : t ≤ 48)
    (h : (3856*(7710*t+1))^4-1 ∣ 2^(3856*(7710*t+1))-1) : False := by
  interval_cases t <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_progression_49_72 {t : ℕ} (hlo : 49 ≤ t) (hhi : t ≤ 72)
    (h : (3856*(7710*t+1))^4-1 ∣ 2^(3856*(7710*t+1))-1) : False := by
  interval_cases t <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_progression_73_96 {t : ℕ} (hlo : 73 ≤ t) (hhi : t ≤ 96)
    (h : (3856*(7710*t+1))^4-1 ∣ 2^(3856*(7710*t+1))-1) : False := by
  interval_cases t <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_progression_97_120 {t : ℕ} (hlo : 97 ≤ t) (hhi : t ≤ 120)
    (h : (3856*(7710*t+1))^4-1 ∣ 2^(3856*(7710*t+1))-1) : False := by
  interval_cases t <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_progression_121_144 {t : ℕ} (hlo : 121 ≤ t) (hhi : t ≤ 144)
    (h : (3856*(7710*t+1))^4-1 ∣ 2^(3856*(7710*t+1))-1) : False := by
  interval_cases t <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_progression_145_168 {t : ℕ} (hlo : 145 ≤ t) (hhi : t ≤ 168)
    (h : (3856*(7710*t+1))^4-1 ∣ 2^(3856*(7710*t+1))-1) : False := by
  interval_cases t <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_progression_169_192 {t : ℕ} (hlo : 169 ≤ t) (hhi : t ≤ 192)
    (h : (3856*(7710*t+1))^4-1 ∣ 2^(3856*(7710*t+1))-1) : False := by
  interval_cases t <;> exact no_hasler_cert40 (by decide) (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem branch241_progression_193_214 {t : ℕ} (hlo : 193 ≤ t) (hhi : t ≤ 214)
    (h : (3856*(7710*t+1))^4-1 ∣ 2^(3856*(7710*t+1))-1) : False := by
  interval_cases t <;> exact no_hasler_cert40 (by decide) (by decide) h

private theorem branch241_progression_all {t : ℕ} (hlo : 1 ≤ t) (hhi : t ≤ 214)
    (h : (3856*(7710*t+1))^4-1 ∣ 2^(3856*(7710*t+1))-1) : False := by
  by_cases hb24 : t ≤ 24
  · exact branch241_progression_1_24 (by omega) hb24 h
  by_cases hb48 : t ≤ 48
  · exact branch241_progression_25_48 (by omega) hb48 h
  by_cases hb72 : t ≤ 72
  · exact branch241_progression_49_72 (by omega) hb72 h
  by_cases hb96 : t ≤ 96
  · exact branch241_progression_73_96 (by omega) hb96 h
  by_cases hb120 : t ≤ 120
  · exact branch241_progression_97_120 (by omega) hb120 h
  by_cases hb144 : t ≤ 144
  · exact branch241_progression_121_144 (by omega) hb144 h
  by_cases hb168 : t ≤ 168
  · exact branch241_progression_145_168 (by omega) hb168 h
  by_cases hb192 : t ≤ 192
  · exact branch241_progression_169_192 (by omega) hb192 h
  exact branch241_progression_193_214 (by omega) hhi h

/-- All bounded q in the remaining p=241 branch are excluded. -/
theorem no_sixteen_241_semiprime_bounded_q {q : ℕ} (hq : q.Prime)
    (hlo : 241 ≤ q) (hhi : q ≤ 1653796)
    (h : (3856*q)^4-1 ∣ 2^(3856*q)-1) : False := by
  by_cases hs : q ≤ 322
  · exact branch241_small_all hlo hs h
  obtain ⟨t,ht,hqt⟩ := sixteen_241_semiprime_progression hq (by omega) h
  have htbound : t ≤ 214 := by omega
  rw [hqt] at h
  exact branch241_progression_all ht htbound h

/-- The two remaining semiprime regimes are disjoint: the smaller prime is
    241 exactly in the large-q regime, if a solution exists. -/
theorem sixteen_semiprime_large_q_iff_241 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≤ q)
    (h : (16*p*q)^4-1 ∣ 2^(16*p*q)-1) :
    1653796 < q ↔ p = 241 := by
  constructor
  · intro hqbig
    exact sixteen_semiprime_large_q_prime_241 hp hq hp2 hq2 hpq hqbig h
  · intro he
    subst p
    by_contra! hs
    exact no_sixteen_241_semiprime_bounded_q hq hpq hs h

end HaslerPartial

#print axioms HaslerPartial.sixteen_241_semiprime_predecessor_gcd
#print axioms HaslerPartial.sixteen_241_semiprime_progression
#print axioms HaslerPartial.no_sixteen_241_semiprime_bounded_q
#print axioms HaslerPartial.sixteen_semiprime_large_q_iff_241

namespace HaslerPartial

private theorem branch241_size_conditions {q : ℕ} (hq : q.Prime)
    (hbig : 1653796 < q) :
    1 < 3856*q ∧ 3856*q < (2*q^(0+1))^2 ∧
      (3856*q)^2 < (4*q^(0+1))^3 := by
  refine ⟨by omega, ?_, ?_⟩
  · simp only [Nat.zero_add,pow_one]
    have hm := Nat.mul_lt_mul_of_pos_right (show 964 < q by omega) hq.pos
    nlinarith only [hm]
  · simp only [Nat.zero_add,pow_one]
    have hm := Nat.mul_lt_mul_of_pos_right (show 232324 < q by omega)
      (show 0 < q*q by positivity)
    nlinarith only [hm]

/-- The predecessor has exact multiplicative order 3856, not just a divisor. -/
theorem sixteen_241_semiprime_exact_order {q : ℕ} (hq : q.Prime)
    (hbig : 1653796 < q) (h : (3856*q)^4-1 ∣ 2^(3856*q)-1) :
    orderOf (2 : ZMod (3856*q-1)) = 3856 := by
  obtain ⟨hk,hsmall,_⟩ := branch241_size_conditions hq hbig
  have ht := odd_predecessor_individual_reduction (r := 3856) (a := 1) (b := 0)
    hk hq (by omega) (by simp : 3856*q = 3856*q^1) hsmall h
  have ht' : 3856*q-1 ∣ 2^3856-1 := by simpa using ht
  let d := orderOf (2 : ZMod (3856*q-1))
  have hd : d ∣ 16*241 := orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd ht')
  have hnd : 3856*q-1 ∣ 2^d-1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by decide))).mp
    apply (ZMod.natCast_eq_natCast_iff 1 (2^d) (3856*q-1)).mp
    simp [d]
  have hg := sixteen_241_semiprime_predecessor_gcd hq (by omega) h
  have h257 : 257 ∣ 3856*q-1 := by
    have hh : 3855 ∣ 3856*q-1 := by
      rw [← hg]
      exact Nat.gcd_dvd_left _ _
    exact (by decide : 257 ∣ 3855).trans hh
  have hnot16 : ¬ d ∣ 16 := by
    intro hh
    obtain ⟨u,hu⟩ := hh
    have hx := hnd.trans (Nat.sub_one_dvd_pow_sub_one (2^d) u)
    rw [← pow_mul, ← hu] at hx
    have hle := Nat.le_of_dvd (by decide : 0 < (2:ℕ)^16-1) hx
    omega
  have hnot1928 : ¬ d ∣ 1928 := by
    intro hh
    obtain ⟨u,hu⟩ := hh
    have hx := hnd.trans (Nat.sub_one_dvd_pow_sub_one (2^d) u)
    rw [← pow_mul, ← hu] at hx
    have hz := pow_two_eq_one_of_dvd (h257.trans hx)
    exact (certPow_ne_one (f := 12) (2 : ZMod 257) (by decide : 1928 < 2^12)
      (by decide)) hz
  obtain ⟨x,y,hx,hy,he⟩ := dvd_mul.mp hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 241)).mp hy with hy | hy
  · exfalso
    apply hnot16
    simpa [he,hy] using hx
  · have hx' : x ∣ 2^4 := hx
    obtain ⟨i,hi,hei⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx'
    by_cases hi4 : i = 4
    · change d = 3856
      rw [he,hy,hei,hi4] <;> decide
    · exfalso
      apply hnot1928
      rw [he,hy,hei]
      exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega : i ≤ 3)) (dvd_refl 241)

private theorem divisor65535_241_one {d : ℕ} (hd : d ∣ 65535)
    (hm : d ≡ 1 [MOD 241]) : d = 1 := by
  rcases divisors65535_cases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Nat.ModEq] at hm <;> rfl

/-- The successor gcds are exact even when either successor is prime. -/
theorem sixteen_241_semiprime_exact_gcds {q : ℕ} (hq : q.Prime)
    (hbig : 1653796 < q) (h : (3856*q)^4-1 ∣ 2^(3856*q)-1) :
    (3856*q-1).gcd 65535 = 3855 ∧
    (3856*q+1).gcd 65535 = 1 ∧ ((3856*q)^2+1).gcd 65535 = 1 := by
  let k := 3856*q
  obtain ⟨hk,hsmall,hlarge⟩ := branch241_size_conditions hq hbig
  have hkbig : 65535 < k := by dsimp [k]; omega
  have hp : Nat.Prime 241 := by decide
  have hpk : 241 ∣ k := ⟨16*q,by dsimp [k]; ring⟩
  have hz : k ≡ 0 [MOD 241] := Nat.modEq_zero_iff_dvd.mpr hpk
  have hkr : k = 3856*q^1 := by simp [k]
  refine ⟨sixteen_241_semiprime_predecessor_gcd hq (by omega) h, ?_, ?_⟩
  · change (k+1).gcd 65535 = 1
    by_cases hprime : (k+1).Prime
    · exact large_prime_gcd65535 hprime (by omega)
    · have ht := odd_successor_individual_reduction (a := 1) (b := 0) hk hq (by omega) hkr hsmall hprime h
      exact divisor65535_241_one (Nat.gcd_dvd_right _ _)
        (sixteen_gcd_plus_of_trim hp (by omega) (eight_coprime_plus hp hpk)
          (by simpa using hz.add_right 1) (by simpa using ht))
  · change (k^2+1).gcd 65535 = 1
    by_cases hprime : (k^2+1).Prime
    · exact large_prime_gcd65535 hprime (by nlinarith only [hkbig, hk, Nat.mul_le_mul_left k hk.le])
    · have ht := odd_square_successor_individual_reduction (a := 1) (b := 0) hk hq (by omega) hkr hlarge hprime h
      exact divisor65535_241_one (Nat.gcd_dvd_right _ _)
        (sixteen_gcd_plus_of_trim hp (by positivity)
          (eight_coprime_plus hp (hpk.trans (dvd_pow_self k (by decide : 2 ≠ 0))))
          (by simpa using (hz.pow 2).add_right 1) (by simpa using ht))

/-- All divisors of both successors belong to the progression 1 modulo 241. -/
theorem sixteen_241_semiprime_successor_divisors {q d : ℕ} (hq : q.Prime)
    (hbig : 1653796 < q) (h : (3856*q)^4-1 ∣ 2^(3856*q)-1)
    (hd : d ∣ 3856*q+1 ∨ d ∣ (3856*q)^2+1) : d ≡ 1 [MOD 241] := by
  let k := 3856*q
  obtain ⟨hk,hsmall,hlarge⟩ := branch241_size_conditions hq hbig
  have hp : Nat.Prime 241 := by decide
  have hpk : 241 ∣ k := ⟨16*q,by dsimp [k]; ring⟩
  have hz : k ≡ 0 [MOD 241] := Nat.modEq_zero_iff_dvd.mpr hpk
  have hkr : k = 3856*q^1 := by simp [k]
  have hg := sixteen_241_semiprime_exact_gcds hq hbig h
  have aux {n : ℕ} (hn : 0 < n) (hdn : d ∣ n) (hc : n.Coprime 241)
      (hcM : n.Coprime 65535) (hnmod : n ≡ 1 [MOD 241])
      (ht : ¬ n.Prime → n ∣ 2^3856-1) : d ≡ 1 [MOD 241] := by
    by_cases hprime : n.Prime
    · rcases (Nat.dvd_prime hprime).mp hdn with he | he
      · rw [he]
      · rwa [he]
    · have hd0 := (Nat.pos_of_dvd_of_pos hdn hn).ne'
      have hconst : 2^(16*(241:ℕ)^0)-1 = 65535 := by decide
      have hcM' : d.Coprime (2^(16*(241:ℕ)^0)-1) := by
        rw [hconst]
        exact hcM.coprime_dvd_left hdn
      have hN : d ∣ 2^(16*(241:ℕ)^1)-1 := by simpa using hdn.trans (ht hprime)
      have hh := coprime_mersenne_divisor_congruence (r := 16) (a := 1) (b := 0)
        hd0 (by decide) hp (by decide) (hc.coprime_dvd_left hdn) hcM' hN
      simpa using hh
  rcases hd with hd | hd
  · exact aux (n := k+1) (by omega) hd (eight_coprime_plus hp hpk) hg.2.1
      (by simpa using hz.add_right 1) (fun hn => by
        simpa using odd_successor_individual_reduction (a := 1) (b := 0) hk hq (by omega) hkr hsmall hn h)
  · exact aux (n := k^2+1) (by positivity) hd
      (eight_coprime_plus hp (hpk.trans (dvd_pow_self k (by decide : 2 ≠ 0)))) hg.2.2
      (by simpa using (hz.pow 2).add_right 1) (fun hn => by
        simpa using odd_square_successor_individual_reduction (a := 1) (b := 0) hk hq (by omega) hkr hlarge hn h)

end HaslerPartial

#print axioms HaslerPartial.sixteen_241_semiprime_exact_order
#print axioms HaslerPartial.sixteen_241_semiprime_exact_gcds
#print axioms HaslerPartial.sixteen_241_semiprime_successor_divisors

namespace HaslerPartial

/-- A successor factor in the progression 1 modulo 2*m either gives the
smallest possible factorization or forces a larger gap. -/
theorem successor_factor_gap_general {k q m : ℕ}
    (hq : 1 < q) (hlt : q < k+1) (hm : 0 < m) (hodd : Odd m)
    (h4 : 4 ∣ k) (hd : q ∣ k+1) (hmk : 2*m ∣ k)
    (hmq : 2*m ∣ q-1) : k = 4*m^2+4*m ∨ 12*m^2+8*m ≤ k := by
  obtain ⟨r, hr⟩ := hd
  have hr1 : 1 < r := by
    by_contra! hh
    interval_cases r <;> simp_all
  have hqmod := Nat.modEq_of_dvd' hq.le hmq
  have hn : 1 ≡ q*r [MOD 2*m] := by
    rw [← hr]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hmk).symm.add_right 1
  obtain ⟨u,hu⟩ := hmq
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' hr1.le).mp (cofactor_one_mod hqmod hn)
  have hqe : q = 2*m*u+1 := by omega
  have hre : r = 2*m*v+1 := by omega
  have hu1 : 1 ≤ u := by
    by_contra! hh
    have he : u = 0 := by omega
    simp [he] at hqe
    omega
  have hv1 : 1 ≤ v := by
    by_contra! hh
    have he : v = 0 := by omega
    simp [he] at hre
    omega
  have hbal : k = 4*m^2*(u*v)+2*m*(u+v) := by
    rw [hqe,hre] at hr
    nlinarith only [hr]
  have hu_le : u ≤ u*v := by
    simpa using Nat.mul_le_mul_left u hv1
  have hv_le : v ≤ u*v := by
    simpa using Nat.mul_le_mul_right v hu1
  obtain ⟨w,hw⟩ := hodd
  by_cases hex : k = 4*m^2+4*m
  · exact Or.inl hex
  · right
    have hprod : 3 ≤ u*v := by
      by_contra! hh
      have hu2 : u ≤ 2 := by omega
      have hv2 : v ≤ 2 := by omega
      interval_cases u <;> interval_cases v <;>
        (try norm_num at hh) <;> (try norm_num at hbal)
      all_goals omega
    have hsum : 4 ≤ u+v := by
      by_contra! hh
      have hu2 : u ≤ 2 := by omega
      have hv2 : v ≤ 2 := by omega
      interval_cases u <;> interval_cases v <;> (try norm_num at hprod hh) <;> omega
    have hp := Nat.mul_le_mul_left (4*m^2) hprod
    have hs := Nat.mul_le_mul_left (2*m) hsum
    nlinarith only [hbal,hp,hs]

/-- Exact two-adic valuation two excludes the exceptional factorization. -/
theorem successor_factor_gap_four_mod_eight {k q m : ℕ}
    (hq : 1 < q) (hlt : q < k+1) (hm : 0 < m) (hodd : Odd m)
    (h4 : 4 ∣ k) (hd : q ∣ k+1) (hmk : 2*m ∣ k)
    (hmq : 2*m ∣ q-1) (hk8 : k%8 = 4) : 12*m^2+8*m ≤ k := by
  rcases successor_factor_gap_general hq hlt hm hodd h4 hd hmk hmq with he | hb
  · obtain ⟨w,hw⟩ := hodd
    have hmadd : m+1 = 2*(w+1) := by omega
    have h8 : 8 ∣ k := ⟨m*(w+1),by
      calc
        k = 4*m*(m+1) := by rw [he]; ring
        _ = 8*(m*(w+1)) := by rw [hmadd]; ring⟩
    omega
  · exact hb

theorem odd_successor_individual_reduction_gap_four_mod_eight {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hp2 : p ≠ 2) (hkr : k = r*p^a)
    (hk8 : k%8 = 4) (hsmall : k < 12*(p^(b+1))^2+8*p^(b+1)) (hn : ¬ (k+1).Prime)
    (h : k^4-1 ∣ 2^k-1) : k+1 ∣ 2^(r*p^b)-1 := by
  have hplus := eight_add_one_dvd (by omega : 0 < k) h
  have hc : (k+1).Coprime k := by
    by_contra hc
    obtain ⟨q,hq,hq1,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqk).mpr hq1)
  apply individual_trim hp hkr hplus
  intro hpd
  obtain ⟨q,hq,hqd,hqpe⟩ := prime_order_witness (by omega : 0 < k) hc
    hplus hp (Nat.succ_pos b) hpd
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqd.trans hplus)
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact hne (ZMod.natCast_self 2)
  have hmk := hqpe.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hmq := hqpe.trans (ZMod.orderOf_dvd_card_sub_one hne)
  have hc2 := parity_coprime_two_power (e := b+1) hp hp2
  have h2k : 2 ∣ k := (show 2 ∣ 4 by decide).trans (four_dvd_of_divisibility hk h)
  have hlt : q < k+1 := by
    have hle := Nat.le_of_dvd (by omega : 0 < k+1) hqd
    by_contra hh
    have heq : q = k+1 := by omega
    exact hn (heq ▸ hq)
  exact (not_le_of_gt hsmall) (successor_factor_gap_four_mod_eight hq.one_lt hlt
    (pow_pos hp.pos _) ((hp.odd_of_ne_two hp2).pow) (four_dvd_of_divisibility hk h) hqd
    (hc2.mul_dvd_of_dvd_of_dvd h2k hmk)
    (hc2.mul_dvd_of_dvd_of_dvd (parity_two_dvd_prime_sub_one hq hq2) hmq) hk8)

end HaslerPartial

#print axioms HaslerPartial.successor_factor_gap_general
#print axioms HaslerPartial.successor_factor_gap_four_mod_eight
#print axioms HaslerPartial.odd_successor_individual_reduction_gap_four_mod_eight


namespace HaslerPartial

/-- A parity refinement of the cubic factor gap: if the quotient of k by
    the even progression modulus M is odd, the cubic lower bound improves. -/
theorem square_successor_factor_gap_odd_cofactor {k q M c : ℕ}
    (hq : 1 < q) (hlt : q < k^2+1) (hm : 0 < M)
    (hme : M%2 = 0) (hco : c%2 = 1) (hkc : k = M*c)
    (hd : q ∣ k^2+1) (hmq : M ∣ q-1) :
    2*M^3 ≤ k^2+3*M^2 := by
  obtain ⟨r,hr⟩ := hd
  have hr1 : 1 < r := by
    by_contra! hh
    have hle : q * r ≤ q * 1 := Nat.mul_le_mul_left q hh
    rw [Nat.mul_one, ← hr] at hle
    exact (Nat.not_le_of_lt hlt) hle
  have hmk : M ∣ k := ⟨c,hkc⟩
  have hqmod := Nat.modEq_of_dvd' hq.le hmq
  have hn : 1 ≡ q*r [MOD M] := by
    rw [← hr]
    simpa using ((Nat.modEq_zero_iff_dvd.mpr hmk).pow 2).symm.add_right 1
  obtain ⟨u,hu⟩ := hmq
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' hr1.le).mp (cofactor_one_mod hqmod hn)
  have hqu : q = M*u+1 := by omega
  have hrv : r = M*v+1 := by omega
  have hu' : 0 < u := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at hqu
    omega
  have hv' : 0 < v := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at hrv
    omega
  have hEq : M*c^2 = M*(u*v)+(u+v) := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [hkc,hqu,hrv] at hr
    nlinarith only [hr]
  have huv : M ∣ u+v := (Nat.dvd_add_iff_right (dvd_mul_right M (u*v))).mpr
    (hEq ▸ dvd_mul_right M (c^2))
  obtain ⟨s,hs⟩ := huv
  have hspos : 1 ≤ s := by
    by_contra! hh
    have hz : s = 0 := by omega
    simp [hz] at hs
    omega
  have hcEq : c^2 = u*v+s := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [hEq,hs]
    ring
  have hprod : u+v ≤ u*v+1 := by
    obtain ⟨u',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu'.ne'
    obtain ⟨v',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv'.ne'
    nlinarith only [Nat.zero_le (u'*v')]
  have hcBound : 2*M ≤ c^2+3 := by
    by_cases hsone : s = 1
    · have hsum : u+v = M := by simpa [hsone] using hs
      have hc2 : c^2%2 = 1 := by
        rw [pow_two,Nat.mul_mod,hco] <;> decide
      have hprodEven : (u*v)%2 = 0 := by omega
      have hsumEven : (u+v)%2 = 0 := by omega
      have hu2 : 2 ≤ u := by
        by_contra! hh
        have he : u = 1 := by omega
        simp [he] at hprodEven hsumEven <;> omega
      have hv2 : 2 ≤ v := by
        by_contra! hh
        have he : v = 1 := by omega
        simp [he] at hprodEven hsumEven <;> omega
      have hprod2 : 2*(u+v) ≤ u*v+4 := by
        obtain ⟨x,hx⟩ : ∃ x : ℕ, u = x+2 := ⟨u-2,by omega⟩
        obtain ⟨y,hy⟩ : ∃ y : ℕ, v = y+2 := ⟨v-2,by omega⟩
        rw [hx,hy]
        nlinarith only [Nat.zero_le (x*y)]
      omega
    · have hms := Nat.mul_le_mul_left M (show 2 ≤ s by omega)
      omega
  calc
    2*M^3 = M^2*(2*M) := by ring
    _ ≤ M^2*(c^2+3) := Nat.mul_le_mul_left _ hcBound
    _ = k^2+3*M^2 := by rw [hkc]; ring

/-- Specialize the refined cubic gap to exact two-adic valuation two. -/
theorem square_successor_factor_gap_four_mod_eight {k q m : ℕ}
    (hq : 1 < q) (hlt : q < k^2+1) (hm : 0 < m)
    (hk8 : k%8 = 4) (hd : q ∣ k^2+1)
    (hmk : 4*m ∣ k) (hmq : 4*m ∣ q-1) :
    2*(4*m)^3 ≤ k^2+3*(4*m)^2 := by
  obtain ⟨c,hc⟩ := hmk
  have hco : c%2 = 1 := by
    by_contra! hh
    have he : c = 2*(c/2) := by omega
    have h8 : 8 ∣ k := ⟨m*(c/2),by
      calc
        k = (4*m)*c := hc
        _ = (4*m)*(2*(c/2)) := congrArg (fun n => (4*m)*n) he
        _ = 8*(m*(c/2)) := by ring⟩
    omega
  exact square_successor_factor_gap_odd_cofactor hq hlt (by omega)
    (by omega) hco hc hd hmq

/-- The quadratic successor can be trimmed at the improved parity bound,
    without any assumption that it is composite. -/
theorem odd_square_successor_reduction_gap_four_mod_eight {k r p a b : ℕ}
    (hk : 1 < k) (hp : p.Prime) (hp2 : p ≠ 2) (hkr : k = r*p^a)
    (hk8 : k%8 = 4)
    (hlarge : k^2+3*(4*p^(b+1))^2 < 2*(4*p^(b+1))^3)
    (h : k^4-1 ∣ 2^k-1) : k^2+1 ∣ 2^(r*p^b)-1 := by
  have hn := quadratic_successor_composite_of_four_mod_eight hk8 h
  have hs := square_add_one_dvd_of_divisibility h
  have hc : (k^2+1).Coprime k := by
    by_contra hc
    obtain ⟨q,hq,hq1,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hqk2 := hqk.trans (dvd_pow_self k (by decide : 2 ≠ 0))
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqk2).mpr hq1)
  apply individual_trim hp hkr hs
  intro hpd
  obtain ⟨q,hq,hqd,hqpe⟩ := prime_order_witness (by omega : 0 < k) hc
    hs hp (Nat.succ_pos b) hpd
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hqd.trans hs)
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact hne (ZMod.natCast_self 2)
  have hmk := hqpe.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hmq := hqpe.trans (ZMod.orderOf_dvd_card_sub_one hne)
  have hc4 : (4 : ℕ).Coprime (p^(b+1)) :=
    (parity_coprime_two_power (e := b+1) hp hp2).pow_left 2
  have hlt : q < k^2+1 := by
    have hle := Nat.le_of_dvd (by positivity : 0 < k^2+1) hqd
    by_contra hh
    have heq : q = k^2+1 := by omega
    exact hn (heq ▸ hq)
  exact (not_le_of_gt hlarge) (square_successor_factor_gap_four_mod_eight
    hq.one_lt hlt (pow_pos hp.pos _) hk8 hqd
    (hc4.mul_dvd_of_dvd_of_dvd (four_dvd_of_divisibility hk h) hmk)
    (hc4.mul_dvd_of_dvd_of_dvd (parity_four_dvd_square_successor_prime hq hq2 hqd) hmq))

end HaslerPartial

#print axioms HaslerPartial.square_successor_factor_gap_odd_cofactor
#print axioms HaslerPartial.square_successor_factor_gap_four_mod_eight
#print axioms HaslerPartial.odd_square_successor_reduction_gap_four_mod_eight
