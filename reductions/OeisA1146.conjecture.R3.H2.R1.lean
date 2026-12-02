import OMAReductions.R_OeisA1146_conjecture_R3
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

-- Reduction OeisA1146.conjecture.R3.H2.R1 of step OeisA1146.conjecture.R3.H2
-- Credit: @artificialkral
-- Related upstream reductions and shared predecessor/Fermat lemmas:
-- https://github.com/lefttosolve2/open-math-agents/pull/126176
-- https://github.com/lefttosolve2/open-math-agents/pull/126697

/-!
# Predecessor-successor dyadic reduction and closure of the absorbed branch for OeisA1146.R3.H2

Given `1 < k` with `k ^ 4 - 1 ∣ 2 ^ k - 1`, write `k = 2 ^ a * m` with `Odd m`:
1. **Powers of two (`m = 1`):** `k = 2 ^ a` already satisfies `2 ^ a ∣ k` and
   `k ^ 4 - 1 ∣ 2 ^ (2 ^ a) - 1`, closing every power of two immediately.
2. **Quadratic reciprocity and predecessor prime bounds:** `4 ∣ k`, and any odd prime
   `p ∣ orderOf (2 : ZMod q)` at a prime `q ∣ k - 1` forces `4 * p ∣ k`, `2 * p ∣ q - 1`,
   `2 * p ∣ (k - 1) / q + 1`, `4 * p ^ 2 ≤ k`, `36 < k`, and (when `q % 4 = 1`)
   `4 * p ∣ q - 1`, `4 * p ∣ (k - 1) / q + 1`, and `16 * p ^ 2 ≤ k`. Hypothesis `H1` excludes
   such odd primes, forcing `orderOf (2 : ZMod (k - 1)) = 2 ^ t` with `2 ^ t ∣ k` (`t ≤ a`).
3. **Complete elimination of `t ≤ 6`:** Euler-Lucas congruences (`2 ^ (i + 2) ∣ q - 1` for
   `q ∣ 2 ^ (2 ^ i) + 1`, `i ≥ 2`), forced `255 ∣ k - 1`, and Euler-Lucas primality of `6700417`
   rule out every non-power-of-two candidate with `t ≤ 6`.
4. **Structural invariants for `7 ≤ t` and automatic closure of the absorbed branch:**
   For `7 ≤ t ≤ a`, we prove `255 ∣ k - 1`, `k % 9 = 4 ∨ k % 9 = 7`, the quadratic order gap
   `6 * (2 ^ t) ^ 2 ≤ k + 5 * 2 ^ t`, and the highest Fermat layer split `k - 1 = A * B`
   (`B ∣ F_{t - 1}`). Splitting `(k + 1) * (k ^ 2 + 1) = g * f` against `2 ^ (2 ^ a) - 1 = (k - 1) * C`:
   - if `f = 1` (the absorbed branch), `k ^ 4 - 1 ∣ 2 ^ (2 ^ a) - 1` holds directly at `h = a`;
   - if `1 < f`, hypothesis `H2` rules out the unabsorbed geometric-sum divisor `f`.
-/

namespace OMA.R_OeisA1146_conjecture_R3_H2_R1

private theorem order_test (n k : ℕ) :
    orderOf (2 : ZMod n) ∣ k ↔ n ∣ 2 ^ k - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide)),
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  exact eq_comm

private theorem pow_two_eq_one_of_dvd {k q : ℕ} (h : q ∣ 2 ^ k - 1) :
    (2 : ZMod q) ^ k = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((order_test q k).mpr h)

private theorem quartic_factors {k : ℕ} (hk : 1 ≤ k) :
    (k - 1) * ((k + 1) * (k ^ 2 + 1)) = k ^ 4 - 1 := by
  have hk2 : 1 ≤ k ^ 2 := pow_pos (by omega : 0 < k) 2
  have hk4 : 1 ≤ k ^ 4 := pow_pos (by omega : 0 < k) 4
  zify [hk, hk2, hk4]
  ring

private theorem sub_one_dvd_of_divisibility {k : ℕ} (h : k ^ 4 - 1 ∣ 2 ^ k - 1) :
    k - 1 ∣ 2 ^ k - 1 :=
  (Nat.sub_one_dvd_pow_sub_one k 4).trans h

private theorem add_one_dvd_of_divisibility {k : ℕ} (hk : 1 ≤ k) (h : k ^ 4 - 1 ∣ 2 ^ k - 1) :
    k + 1 ∣ 2 ^ k - 1 := by
  rw [← quartic_factors hk] at h
  exact ((dvd_mul_right (k + 1) (k ^ 2 + 1)).trans (dvd_mul_left _ (k - 1))).trans h

private theorem sq_add_one_dvd_of_divisibility {k : ℕ} (hk : 1 ≤ k) (h : k ^ 4 - 1 ∣ 2 ^ k - 1) :
    k ^ 2 + 1 ∣ 2 ^ k - 1 := by
  rw [← quartic_factors hk] at h
  exact ((dvd_mul_left (k ^ 2 + 1) (k + 1)).trans (dvd_mul_left _ (k - 1))).trans h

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
        h q hq (hd.trans (dvd_mul_right a b))
      have hb := ihb (right_ne_zero_of_mul hab) fun q hq hd =>
        h q hq (hd.trans (dvd_mul_left b a))
      rw [Nat.mul_mod]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

private theorem even_of_divisibility {k : ℕ} (hk : 1 < k) (h : k ^ 4 - 1 ∣ 2 ^ k - 1) :
    Even k := by
  rcases Nat.even_or_odd k with he | ho
  · exact he
  have hleft : Even (k ^ 4 - 1) := Nat.Odd.sub_odd ho.pow odd_one
  have hright : Odd (2 ^ k - 1) :=
    Nat.Even.sub_odd (Nat.one_le_pow k 2 (by decide))
      (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : k ≠ 0))) odd_one
  exact (hright.not_two_dvd_nat ((even_iff_two_dvd.mp hleft).trans h)).elim

private theorem four_dvd_of_divisibility {k : ℕ} (hk : 1 < k) (h : k ^ 4 - 1 ∣ 2 ^ k - 1) :
    4 ∣ k := by
  by_contra hn
  have hke := even_iff_two_dvd.mp (even_of_divisibility hk h)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = 4 * j + 2 := ⟨k / 4, by omega⟩
  have hNmod : (k ^ 2 + 1) % 8 = 5 := by
    have hN : k ^ 2 + 1 = 8 * (2 * j ^ 2 + 2 * j) + 5 := by rw [hj]; ring
    omega
  have hN := mod_eight_of_prime_divisors (k ^ 2 + 1) (by positivity) ?_
  · omega
  intro q hq hd
  let : Fact q.Prime := ⟨hq⟩
  have hpow := pow_two_eq_one_of_dvd (hd.trans (sq_add_one_dvd_of_divisibility hk.le h))
  have hq2 : q ≠ 2 := by
    rintro rfl
    have ht : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [ht, zero_pow (by omega : k ≠ 0)] at hpow
    exact zero_ne_one hpow
  apply (ZMod.exists_sq_eq_two_iff hq2).mp
  have hkq : (k : ZMod q) ^ 2 = -1 := by
    have hz : ((k ^ 2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    linear_combination hz
  have hz : ((2 : ZMod q) ^ (2 * j + 1)) ^ 2 = 1 := by
    rw [← pow_mul, show (2 * j + 1) * 2 = k by omega]
    exact hpow
  have hw : ((2 : ZMod q) ^ (j + 1)) ^ 2 = 2 * (2 : ZMod q) ^ (2 * j + 1) := by
    rw [← pow_mul, ← pow_succ', show (j + 1) * 2 = 2 * j + 1 + 1 by omega]
  rcases sq_eq_one_iff.mp hz with hz1 | hz1
  · exact ⟨(2 : ZMod q) ^ (j + 1), by rw [← pow_two, hw, hz1, mul_one]⟩
  · exact ⟨(k : ZMod q) * (2 : ZMod q) ^ (j + 1), by rw [← pow_two, mul_pow, hkq, hw, hz1]; ring⟩

private theorem prime_order_witness {n k p e : ℕ} (hk : 0 < k) (hc : n.Coprime k)
    (h : n ∣ 2 ^ k - 1) (hp : p.Prime) (he : 0 < e)
    (hpe : p ^ e ∣ orderOf (2 : ZMod n)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ p ^ e ∣ orderOf (2 : ZMod q) := by
  let d := orderOf (2 : ZMod n)
  have hdk : d ∣ k := (order_test n k).mpr h
  obtain ⟨s, hs⟩ : p ^ e ∣ d := hpe
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let u := s * p ^ f
  have hud : u * p = d := by rw [hs]; dsimp [u]; ring
  have hu : u < d := by
    have hupos : 0 < u := by
      by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hud
      exact (Nat.pos_of_dvd_of_pos hdk hk).ne' hud.symm
    nlinarith [hp.two_le, hud, Nat.mul_le_mul_left u hp.two_le]
  have hnA : ¬ n ∣ 2 ^ u - 1 := fun ha =>
    (not_le_of_gt hu) (Nat.le_of_dvd (by
      by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hud
      exact (Nat.pos_of_dvd_of_pos hdk hk).ne' hud.symm) ((order_test n u).mpr ha))
  have hnd : n ∣ 2 ^ d - 1 := (order_test n d).mp (dvd_refl _)
  let S : ℕ := ∑ i ∈ Finset.range p, ((2 : ℕ) ^ u) ^ i
  have hprod : n ∣ S * (2 ^ u - 1) := by
    change n ∣ (∑ i ∈ Finset.range p, ((2 : ℕ) ^ u) ^ i) * (2 ^ u - 1)
    rwa [geom_sum_mul_of_one_le (Nat.one_le_pow u 2 (by decide)), ← pow_mul, hud]
  have hnS : ¬ n.Coprime S := fun hcop => hnA (hcop.dvd_mul_left.mp hprod)
  obtain ⟨q, hq, hqn, hqS⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnS
  let t := orderOf (2 : ZMod q)
  have htd : t ∣ d := (order_test q d).mpr (hqn.trans hnd)
  have htu : ¬ t ∣ u := by
    intro ht
    have hz : (2 : ZMod q) ^ u = 1 := orderOf_dvd_iff_pow_eq_one.mp ht
    have hqp : q ∣ p :=
      (ZMod.natCast_eq_zero_iff p q).mp (by simpa [S, hz] using (ZMod.natCast_eq_zero_iff S q).mpr hqS)
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, hqn, hqp.trans ((dvd_mul_left p u).trans (hud ▸ hdk))⟩ hc
  rw [hs, mul_comm] at htd
  obtain ⟨x, y, hx, hy, hxy⟩ := dvd_mul.mp htd
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  have hj' : j = f + 1 := by
    by_contra hn'
    exact htu (hxy ▸ Nat.mul_dvd_mul hx (pow_dvd_pow _ (by omega)))
  exact ⟨q, hq, hqn, by change p ^ (f + 1) ∣ t; rw [hxy, hj']; exact dvd_mul_left _ _⟩

private theorem power_two_of_small_period {k : ℕ} (hk : 1 < k)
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
      reduce_mod_char at hm
      revert hm
      decide

private theorem fermat_prod (t : ℕ) :
    (∏ i ∈ Finset.range t, (2 ^ 2 ^ i + 1)) = 2 ^ 2 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, ih]
    set A := 2 ^ 2 ^ t
    have hA1 : 1 ≤ A := Nat.one_le_pow _ 2 (by decide)
    have hsq : A * A = 2 ^ 2 ^ (t + 1) := by
      dsimp only [A]
      rw [← pow_add, ← two_mul, ← pow_succ']
    have hdiff : (A - 1) * (A + 1) = A * A - 1 := by
      zify [hA1, show 1 ≤ A * A from Nat.mul_pos hA1 hA1]
      ring
    rw [hdiff, hsq]

private theorem two_ne_zero_zmod_of_odd_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (2 : ZMod q) ≠ 0 := by
  intro h
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := hq.two_le
  omega

private theorem euler_lucas {i q : ℕ} (hi : 2 ≤ i) (hq : q.Prime)
    (hdvd : q ∣ 2 ^ 2 ^ i + 1) : 2 ^ (i + 2) ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
    have hodd : Odd (2 ^ 2 ^ i + 1) := ⟨2 ^ m, by rw [hm, pow_succ']⟩
    exact hodd.not_two_dvd_nat hdvd
  let : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod_of_odd_prime hq hq2
  have hpow_neg : (2 : ZMod q) ^ (2 ^ i) = -1 := by
    have h0 : ((2 ^ 2 ^ i + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  set a : ZMod q := (2 : ZMod q) ^ (2 ^ (i - 1))
  set b : ZMod q := (2 : ZMod q) ^ (2 ^ (i - 2))
  have hb2 : b ^ 2 = a := by
    dsimp only [a, b]; rw [← pow_mul, ← pow_succ, show i - 2 + 1 = i - 1 by omega]
  have ha2 : a ^ 2 = -1 := by
    dsimp only [a]; rw [← pow_mul, ← pow_succ, show i - 1 + 1 = i by omega]; exact hpow_neg
  set z : ZMod q := b * (a - 1)
  have hz2 : z ^ 2 = 2 := by
    calc z ^ 2 = b ^ 2 * (a ^ 2 - 2 * a + 1) := by dsimp only [z]; ring
      _ = a * (-1 - 2 * a + 1) := by rw [hb2, ha2]
      _ = -2 * a ^ 2 := by ring
      _ = 2 := by rw [ha2]; ring
  have hz_ne : z ≠ 0 := by
    intro hz0; rw [hz0, zero_pow (by decide : 2 ≠ 0)] at hz2; exact h2ne hz2.symm
  have hpow1 : z ^ (2 ^ (i + 1)) = -1 := by
    rw [show 2 ^ (i + 1) = 2 * 2 ^ i by rw [pow_succ'], pow_mul, hz2, hpow_neg]
  have hpow2 : z ^ (2 ^ (i + 2)) = 1 := by
    rw [show 2 ^ (i + 2) = 2 ^ (i + 1) * 2 by rw [pow_succ], pow_mul, hpow1]; ring
  have hneg1_ne : (-1 : ZMod q) ≠ 1 := by
    intro h; apply h2ne; calc (2 : ZMod q) = 1 - (-1) := by ring
      _ = 0 := by rw [h, sub_self]
  have hord_dvd : orderOf z ∣ 2 ^ (i + 2) := orderOf_dvd_of_pow_eq_one hpow2
  have hord_not : ¬ orderOf z ∣ 2 ^ (i + 1) := fun h =>
    hneg1_ne (hpow1 ▸ orderOf_dvd_iff_pow_eq_one.mp h)
  obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj : j = i + 2 := by
    by_contra hne
    exact hord_not (hj_eq ▸ pow_dvd_pow 2 (by omega : j ≤ i + 1))
  exact (hj ▸ hj_eq) ▸ ZMod.orderOf_dvd_card_sub_one hz_ne

private theorem mod32_one_of_primes_mod32 {n : ℕ} (hn : 0 < n)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ n → q % 32 = 1) : n % 32 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; decide
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpn : p ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm⟩ := hpn
      have hm_pos : 0 < m := by
        by_contra h0; rw [show m = 0 by omega, mul_zero] at hm; omega
      have hm_lt : m < n := by nlinarith only [hm, hp.two_le, hm_pos]
      have hp32 : p % 32 = 1 := hprimes p hp (hm ▸ dvd_mul_right p m)
      have hm32 : m % 32 = 1 := ih m hm_lt hm_pos fun q hq hqm =>
        hprimes q hq (hm ▸ dvd_mul_of_dvd_right hqm p)
      rw [hm, Nat.mul_mod, hp32, hm32]

private theorem dvd_255_of_orderOf {k t : ℕ} (ht : 5 ≤ t) (hk : 1 < k)
    (hord : orderOf (2 : ZMod (k - 1)) = 2 ^ t) (hdvd_k : 2 ^ t ∣ k) :
    255 ∣ k - 1 := by
  have hk_dvd_M : k - 1 ∣ 2 ^ 2 ^ t - 1 := (order_test (k - 1) (2 ^ t)).mp (hord ▸ dvd_refl _)
  have hprod_split : 2 ^ 2 ^ t - 1 = 255 * ∏ i ∈ Finset.Ico 3 t, (2 ^ 2 ^ i + 1) := by
    rw [← fermat_prod t]
    have hsplit : Finset.range t = Finset.range 3 ∪ Finset.Ico 3 t := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdis : Disjoint (Finset.range 3) (Finset.Ico 3 t) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit, Finset.prod_union hdis]
    have h255 : (∏ i ∈ Finset.range 3, (2 ^ 2 ^ i + 1)) = 255 := by decide
    rw [h255]
  rw [hprod_split] at hk_dvd_M
  obtain ⟨a, b, ha, hb, hab⟩ := dvd_mul.mp hk_dvd_M
  have hb_pos : 0 < b := by
    by_contra h0; rw [show b = 0 by omega, mul_zero] at hab; omega
  have hb32 : b % 32 = 1 := mod32_one_of_primes_mod32 hb_pos fun q hq hqb => by
    have hdvd := hqb.trans hb
    rw [hq.prime.dvd_finsetProd_iff] at hdvd
    obtain ⟨i, hi_mem, hi_dvd⟩ := hdvd
    have hi3 : 3 ≤ i := (Finset.mem_Ico.mp hi_mem).1
    have h32 : 32 ∣ q - 1 := (pow_dvd_pow 2 (by omega : 5 ≤ i + 2)).trans
      (euler_lucas (by omega) hq hi_dvd)
    obtain ⟨m, hm⟩ := h32
    have := hq.pos
    omega
  have h32k : 32 ∣ k := (pow_dvd_pow 2 ht).trans hdvd_k
  have hk32 : (k - 1) % 32 = 31 := by obtain ⟨m, hm⟩ := h32k; omega
  have ha32 : a % 32 = 31 := by rw [hab, Nat.mul_mod, hb32, mul_one, Nat.mod_mod] at hk32; exact hk32
  have ha_eq : a = 255 := by
    obtain ⟨x, y, hx, hy, rfl⟩ := dvd_mul.mp (show a ∣ 3 * (5 * 17) from ha)
    obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp hy
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hv with rfl | rfl <;> omega
  rw [hab, ha_eq]
  exact dvd_mul_right 255 b

private theorem prime_6700417 : Nat.Prime 6700417 := by
  by_contra hnot
  set p := (6700417 : ℕ).minFac
  have hp : p.Prime := Nat.minFac_prime (by decide)
  have hpdvd : p ∣ 6700417 := Nat.minFac_dvd 6700417
  have hsq : p ^ 2 ≤ 6700417 := Nat.minFac_sq_le_self (by decide) hnot
  have hple : p ≤ 2588 := by nlinarith only [hsq]
  have hF5 : 6700417 ∣ 2 ^ 2 ^ 5 + 1 := by decide
  have h128 : 128 ∣ p - 1 := euler_lucas (by decide : 2 ≤ 5) hp (hpdvd.trans hF5)
  obtain ⟨j, hj⟩ := h128
  have hp2 : 2 ≤ p := hp.two_le
  have hj_pos : 1 ≤ j := by omega
  have hj_lt : j < 21 := by omega
  have hpeq : p = 128 * j + 1 := by omega
  have hno : ∀ x : Fin 21, 1 ≤ x.val → ¬ (128 * x.val + 1) ∣ 6700417 := by decide
  exact hno ⟨j, hj_lt⟩ hj_pos (hpeq ▸ hpdvd)

private theorem not_dvd_mersenne_of_prime_witness {m k p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hpm : p ∣ m) (hm_dvd : m ∣ 2 ^ k - 1)
    (hne : (2 : ZMod p) ^ (k % (p - 1)) ≠ 1) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hpow_p : (2 : ZMod p) ^ k = 1 := pow_two_eq_one_of_dvd (hpm.trans hm_dvd)
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod_of_odd_prime hp hp2)
  have hred : (2 : ZMod p) ^ k = (2 : ZMod p) ^ (k % (p - 1)) := by
    conv_lhs => rw [← Nat.div_add_mod k (p - 1)]
    rw [pow_add, pow_mul, hflt, one_pow, one_mul]
  exact hne (hred ▸ hpow_p)

private theorem elim_t5 {k : ℕ} (hk : 1 < k)
    (hord : orderOf (2 : ZMod (k - 1)) = 2 ^ 5) (hdvd_k : 2 ^ 5 ∣ k)
    (hplus : k + 1 ∣ 2 ^ k - 1) : ∃ s : ℕ, k = 2 ^ s := by
  have h255 := dvd_255_of_orderOf (by decide : 5 ≤ 5) hk hord hdvd_k
  have hk_dvd_M : k - 1 ∣ 2 ^ 2 ^ 5 - 1 := (order_test (k - 1) (2 ^ 5)).mp (hord ▸ dvd_refl _)
  have hnot16 : ¬ k - 1 ∣ 2 ^ 16 - 1 := fun h16 => by
    have hd := (order_test (k - 1) 16).mpr h16
    rw [hord] at hd
    have := Nat.le_of_dvd (by decide : 0 < 16) hd
    omega
  obtain ⟨w, hw⟩ := h255
  have hw_dvd : w ∣ 257 * 65537 := by
    have hM32 : 2 ^ 2 ^ 5 - 1 = 255 * (257 * 65537) := by decide
    rw [hw, hM32] at hk_dvd_M
    exact (mul_dvd_mul_iff_left (by decide : 255 ≠ 0)).mp hk_dvd_M
  obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp hw_dvd
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 65537)).mp hv with rfl | rfl
  · exfalso
    apply hnot16
    rw [hw, mul_one, show (2 : ℕ) ^ 16 - 1 = 255 * 257 by decide]
    exact Nat.mul_dvd_mul_left 255 hu
  · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp hu with rfl | rfl
    · exfalso
      have hk_eq : k = 16711936 := by omega
      subst hk_eq
      exact not_dvd_mersenne_of_prime_witness (p := 11) (by decide) (by decide) (by decide) hplus (by decide)
    · exact ⟨32, by omega⟩

private theorem elim_t6 {k : ℕ} (hk : 1 < k)
    (hord : orderOf (2 : ZMod (k - 1)) = 2 ^ 6) (hdvd_k : 2 ^ 6 ∣ k)
    (hplus : k + 1 ∣ 2 ^ k - 1) (hsq : k ^ 2 + 1 ∣ 2 ^ k - 1) :
    ∃ s : ℕ, k = 2 ^ s := by
  have h255 := dvd_255_of_orderOf (by decide : 5 ≤ 6) hk hord hdvd_k
  have hk_dvd_M : k - 1 ∣ 2 ^ 2 ^ 6 - 1 := (order_test (k - 1) (2 ^ 6)).mp (hord ▸ dvd_refl _)
  have hnot32 : ¬ k - 1 ∣ 2 ^ 32 - 1 := fun h32 => by
    have hd := (order_test (k - 1) 32).mpr h32
    rw [hord] at hd
    have := Nat.le_of_dvd (by decide : 0 < 32) hd
    omega
  obtain ⟨w, hw⟩ := h255
  have hw_dvd : w ∣ (257 * 65537) * (641 * 6700417) := by
    have hM64 : 2 ^ 2 ^ 6 - 1 = 255 * ((257 * 65537) * (641 * 6700417)) := by decide
    rw [hw, hM64] at hk_dvd_M
    exact (mul_dvd_mul_iff_left (by decide : 255 ≠ 0)).mp hk_dvd_M
  obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp hw_dvd
  obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul.mp hu
  obtain ⟨c, d, hc, hd, rfl⟩ := dvd_mul.mp hv
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 65537)).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 641)).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime prime_6700417).mp hd with rfl | rfl
  · exfalso; apply hnot32; rw [hw]; decide
  · exfalso; have hk_eq : k = 1708606336 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 13) (by decide) (by decide) (by decide) hsq (by decide)
  · exfalso; have hk_eq : k = 163456 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 7) (by decide) (by decide) (by decide) hplus (by decide)
  · exfalso; have hk_eq : k = 1095216660736 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 37) (by decide) (by decide) (by decide) hsq (by decide)
  · exfalso; apply hnot32; rw [hw]; decide
  · exfalso; have hk_eq : k = 111976933376896 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 37) (by decide) (by decide) (by decide) hplus (by decide)
  · exfalso; have hk_eq : k = 10712350336 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 13) (by decide) (by decide) (by decide) hplus (by decide)
  · exfalso; have hk_eq : k = 71777214294589696 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 29) (by decide) (by decide) (by decide) hsq (by decide)
  · exfalso; apply hnot32; rw [hw]; decide
  · exfalso; have hk_eq : k = 439111828096 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 37) (by decide) (by decide) (by decide) hsq (by decide)
  · exfalso; have hk_eq : k = 42007936 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 53) (by decide) (by decide) (by decide) hsq (by decide)
  · exfalso; have hk_eq : k = 281470681808896 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 7) (by decide) (by decide) (by decide) hplus (by decide)
  · exfalso; apply hnot32; rw [hw]; decide
  · exfalso; have hk_eq : k = 28778071877862016 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 13) (by decide) (by decide) (by decide) hsq (by decide)
  · exfalso; have hk_eq : k = 2753074036096 := by omega
    subst hk_eq; exact not_dvd_mersenne_of_prime_witness (p := 7) (by decide) (by decide) (by decide) hplus (by decide)
  · exact ⟨64, by omega⟩

private theorem h2_prime_order_gap {q t : ℕ} (hq : q.Prime) (ht5 : 5 ≤ t)
    (ht : orderOf (2 : ZMod q) = 2 ^ t) : 6 * 2 ^ t + 1 ≤ q ∧ 2 ^ (t + 1) ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hpow : (2 : ZMod q) ^ (2 ^ t) = 1 := ht ▸ pow_orderOf_eq_one _
  have hn : (2 : ZMod q) ≠ 0 := by
    intro hz; rw [hz, zero_pow (by positivity : (2 : ℕ) ^ t ≠ 0)] at hpow; exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by rintro rfl; exact hn (ZMod.natCast_self 2)
  have hd := ZMod.orderOf_dvd_card_sub_one hn
  rw [ht] at hd
  have h8 : 8 ∣ q - 1 := (show (8 : ℕ) ∣ 2 ^ t from pow_dvd_pow 2 (by omega : 3 ≤ t)).trans hd
  have hq8 : q % 8 = 1 := by have := hq.two_le; omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
  have hx0 : x ≠ 0 := fun he => hn (by simpa [he] using hx)
  have hhalf : (2 : ZMod q) ^ (q / 2) = 1 := by
    rw [hx, ← pow_two, ← pow_mul, show 2 * (q / 2) = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hhalfD := orderOf_dvd_of_pow_eq_one hhalf
  rw [ht] at hhalfD
  obtain ⟨u, hu⟩ := hhalfD
  have hqe_sub : q - 1 = 2 ^ (t + 1) * u := by
    rw [pow_succ]
    calc q - 1 = (q / 2) * 2 := by omega
      _ = (2 ^ t * 2) * u := by rw [hu]; ring
  have hd_extra : 2 ^ (t + 1) ∣ q - 1 := ⟨u, hqe_sub⟩
  have hqu : q = 2 ^ (t + 1) * u + 1 := by have := hq.two_le; omega
  have not_short {j : ℕ} (hj0 : 0 < j) (hj : 2 * j < 2 ^ t) (he : q = 2 ^ j + 1) : False := by
    have hz : ((2 ^ j + 1 : ℕ) : ZMod q) = 0 := by rw [← he]; exact ZMod.natCast_self q
    push_cast at hz
    have hneg : (2 : ZMod q) ^ j = -1 := by linear_combination hz
    have hp2 : (2 : ZMod q) ^ (2 * j) = 1 := by rw [mul_comm, pow_mul, hneg]; norm_num
    have hdv := orderOf_dvd_of_pow_eq_one hp2
    rw [ht] at hdv
    exact (not_le_of_gt hj) (Nat.le_of_dvd (by omega : 0 < 2 * j) hdv)
  have hexp_lt : ∀ m : ℕ, 5 ≤ m → 2 * (m + 2) < 2 ^ m := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro hm5
      by_cases h : 5 ≤ m
      · have hi := ih h; rw [pow_succ]; omega
      · have he : m = 4 := by omega
        subst he; decide
  have ht_lt := hexp_lt t ht5
  have hu3 : 3 ≤ u := by
    by_contra! hh
    interval_cases u
    · simp at hqu; have := hq.two_le; omega
    · exact not_short (j := t + 1) (by omega) (by omega) (by simpa using hqu)
    · exact not_short (j := t + 2) (by omega) ht_lt (by simpa [pow_succ] using hqu)
  have hb := Nat.mul_le_mul_left (2 ^ (t + 1)) hu3
  rw [pow_succ] at hb hqu
  exact ⟨by omega, hd_extra⟩

private theorem h2_order_gap_uniform {k t : ℕ} (hk : 1 < k) (ht5 : 5 ≤ t)
    (ht : orderOf (2 : ZMod (k - 1)) = 2 ^ t) (hdk : 2 ^ t ∣ k) :
    6 * (2 ^ t) ^ 2 ≤ k + 5 * 2 ^ t := by
  have hD : k - 1 ∣ 2 ^ (2 ^ t) - 1 := (order_test (k - 1) (2 ^ t)).mp (ht ▸ dvd_refl _)
  have hminus : k - 1 ∣ 2 ^ k - 1 := (order_test (k - 1) k).mp (ht ▸ hdk)
  have hc : (k - 1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨q, hq, hqd, hqo0⟩ := prime_order_witness (by omega : 0 < k) hc hminus
    Nat.prime_two (by omega : 0 < t) (by rw [ht])
  have hqo : orderOf (2 : ZMod q) = 2 ^ t :=
    Nat.dvd_antisymm ((order_test q (2 ^ t)).mpr (hqd.trans hD)) hqo0
  obtain ⟨hg, hdq⟩ := h2_prime_order_gap hq ht5 hqo
  obtain ⟨r, hr⟩ := hqd
  have hDq : 2 ^ t ∣ q - 1 := (pow_dvd_pow 2 (by omega : t ≤ t + 1)).trans hdq
  have hkb : k = q * r + 1 := by omega
  have hqmod : 1 ≡ q [MOD 2 ^ t] := Nat.modEq_of_dvd' hq.pos hDq
  have hbmod : q * r + 1 ≡ r + 1 [MOD 2 ^ t] := by simpa using (hqmod.symm.mul_right r).add_right 1
  have hdmod : k ≡ 0 [MOD 2 ^ t] := Nat.modEq_zero_iff_dvd.mpr hdk
  rw [hkb] at hdmod
  have hlow : 2 ^ t ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r) (Nat.modEq_zero_iff_dvd.mp (hbmod.symm.trans hdmod))
  let D : ℕ := 2 ^ t
  change 6 * D + 1 ≤ q at hg
  change D ≤ r + 1 at hlow
  change 6 * D ^ 2 ≤ k + 5 * D
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hprod := Nat.mul_le_mul hg (show D - 1 ≤ r by omega)
  have he : D - 1 + 1 = D := by omega
  have hprod' : (6 * D + 1) * D ≤ q * r + (6 * D + 1) := by
    calc (6 * D + 1) * D = (6 * D + 1) * (D - 1 + 1) := congrArg (fun x : ℕ => (6 * D + 1) * x) he.symm
      _ = (6 * D + 1) * (D - 1) + (6 * D + 1) := by ring
      _ ≤ q * r + (6 * D + 1) := Nat.add_le_add_right hprod _
  nlinarith only [hprod', hkb]

private theorem remove_highest_layer {k s : ℕ} (hk : 1 < k)
    (hd : orderOf (2 : ZMod (k - 1)) = 2 ^ (s + 1)) (hdk : 2 ^ (s + 1) ∣ k) :
    let A := (k - 1).gcd (2 ^ (2 ^ s) - 1)
    ∃ B : ℕ, k - 1 = A * B ∧ 1 < B ∧ B ∣ 2 ^ (2 ^ s) + 1 ∧
      2 ^ (s + 1) ∣ A + 1 ∧ A.Coprime B := by
  dsimp only
  let A := (k - 1).gcd (2 ^ (2 ^ s) - 1)
  have hg : A ∣ k - 1 := Nat.gcd_dvd_left ..
  have ha : A ∣ 2 ^ (2 ^ s) - 1 := Nat.gcd_dvd_right ..
  have hao := (order_test A (2 ^ s)).mpr ha
  obtain ⟨B, hab⟩ := hg
  have hA0 : A ≠ 0 := by intro hh; rw [hh, zero_mul] at hab; omega
  have hdall := (order_test (k - 1) (2 ^ (s + 1))).mp (hd ▸ dvd_refl _)
  have hsplit : 2 ^ (2 ^ (s + 1)) - 1 = (2 ^ (2 ^ s) + 1) * (2 ^ (2 ^ s) - 1) := by
    rw [← fermat_prod (s + 1), Finset.prod_range_succ, fermat_prod, mul_comm]
  rw [hsplit] at hdall
  have hdiv : k - 1 ∣ (2 ^ (2 ^ s) + 1) * A := dvd_mul_gcd_of_dvd_mul hdall
  rw [hab, mul_comm _ A, mul_dvd_mul_iff_left hA0] at hdiv
  have hBgt : 1 < B := by
    by_contra! hh
    interval_cases B
    · simp at hab; omega
    · simp at hab
      have hbad : 2 ^ (s + 1) ∣ 2 ^ s := hd ▸ hab ▸ hao
      have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hbad
      omega
  have order_at_F {q : ℕ} (hq : q.Prime) (hqF : q ∣ 2 ^ (2 ^ s) + 1) :
      orderOf (2 : ZMod q) = 2 ^ (s + 1) := by
    have he := dvd_pow_self 2 (pow_ne_zero s (by decide : (2 : ℕ) ≠ 0))
    have hq2 : q ≠ 2 := by rintro rfl; omega
    have : Fact q.Prime := ⟨hq⟩
    have : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
    have hneg : (2 : ZMod q) ^ (2 ^ s) = -1 :=
      eq_neg_of_add_eq_zero_left (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hqF)
    exact orderOf_eq_prime_pow (by rw [hneg]; exact ZMod.neg_one_ne_one)
      (by rw [pow_succ, pow_mul, hneg]; ring)
  have hbmod : B ≡ 1 [MOD 2 ^ (s + 1)] := by
    have aux : ∀ n : ℕ, n ≠ 0 → n ∣ 2 ^ (2 ^ s) + 1 → n ≡ 1 [MOD 2 ^ (s + 1)] := by
      intro n
      induction n using Nat.recOnMul with
      | zero => simp
      | one => intros; exact Nat.ModEq.rfl
      | prime q hq =>
        intro _ hqB
        have : Fact q.Prime := ⟨hq⟩
        have he := order_at_F hq hqB
        have hn : (2 : ZMod q) ≠ 0 := by
          intro hz; rw [hz, orderOf_zero] at he
          have := pow_pos (by decide : 0 < (2 : ℕ)) (s + 1); omega
        exact (Nat.modEq_of_dvd' hq.pos (he ▸ ZMod.orderOf_dvd_card_sub_one hn)).symm
      | mul u v ihu ihv =>
        intro huv huvF
        simpa using (ihu (left_ne_zero_of_mul huv) ((dvd_mul_right u v).trans huvF)).mul
          (ihv (right_ne_zero_of_mul huv) ((dvd_mul_left v u).trans huvF))
    exact aux B (by omega) hdiv
  have hmod : k ≡ A + 1 [MOD 2 ^ (s + 1)] := by
    have h := (hbmod.mul_left A).add_right 1
    simpa only [← hab, Nat.mul_one, Nat.sub_add_cancel hk.le] using h
  have hnode := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdk))
  refine ⟨B, hab, hBgt, hdiv, hnode, ?_⟩
  by_contra hh
  obtain ⟨q, hq, hqa, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hdq := order_at_F hq (hqb.trans hdiv)
  have hs' := (order_test q (2 ^ s)).mpr (hqa.trans ha)
  rw [hdq] at hs'
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hs'
  omega

private theorem unitary_split {A B C d m : ℕ} (hC : 2 ^ d - 1 = A * C)
    (hAB : A * B ∣ 2 ^ (d * m) - 1) (hA : A ≠ 0) (hBm : B.Coprime m) :
    ∃ g f : ℕ, B = g * f ∧ g ∣ C ∧ f ∣ ∑ i ∈ Finset.range m, (2 ^ d) ^ i ∧
      g.Coprime f ∧ ∀ q : ℕ, q.Prime → q ∣ f → ¬ orderOf (2 : ZMod q) ∣ d := by
  let S : ℕ := ∑ i ∈ Finset.range m, (2 ^ d) ^ i
  have hprod : 2 ^ (d * m) - 1 = A * (C * S) := by
    rw [pow_mul, ← geom_sum_mul_of_one_le (Nat.one_le_pow d 2 (by decide)) m, hC]
    dsimp [S]; ring
  rw [hprod, mul_dvd_mul_iff_left hA] at hAB
  obtain ⟨g, f, hg, hf, hB⟩ := dvd_mul.mp hAB
  have hlocal (q : ℕ) (hq : q.Prime) (hqf : q ∣ f) (ho : orderOf (2 : ZMod q) ∣ d) : False := by
    have hz := orderOf_dvd_iff_pow_eq_one.mp ho
    have hzero := (ZMod.natCast_eq_zero_iff S q).mpr (hqf.trans hf)
    have hqm : q ∣ m := (ZMod.natCast_eq_zero_iff m q).mp (by simpa [S, hz] using hzero)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hB ▸ hqf.trans (dvd_mul_left _ _), hqm⟩ hBm
  refine ⟨g, f, hB, hg, hf, ?_, hlocal⟩
  by_contra hnc
  obtain ⟨q, hq, hqg, hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  apply hlocal q hq hqf
  apply (order_test q d).mpr
  rw [hC]
  exact (hqg.trans hg).trans (dvd_mul_left _ _)

/-- Exclude an odd prime divisor `p` of `orderOf (2 : ZMod q)` at a prime divisor `q ∣ k - 1`,
under `36 < k`, `4 * p ∣ k`, `4 * p ^ 2 ≤ k`, `2 * p ∣ q - 1`, `2 * p ∣ (k - 1) / q + 1`, and
the `16 * p ^ 2 ≤ k` upgrade when `q % 4 = 1`. -/
def H1 : Prop :=
  ∀ k q p : ℕ, 36 < k → 4 * p ∣ k → 4 * p ^ 2 ≤ k →
    (q % 4 = 1 → 4 * p ∣ q - 1 ∧ 4 * p ∣ (k - 1) / q + 1 ∧ 16 * p ^ 2 ≤ k) →
    k ^ 4 - 1 ∣ 2 ^ k - 1 →
    q.Prime → q ∣ k - 1 → p.Prime →
    2 * p ∣ q - 1 → 2 * p ∣ (k - 1) / q + 1 →
    p ∣ orderOf (2 : ZMod q) → p = 2

/-- For non-power-of-two `k = 2 ^ a * m` (`1 < m` odd) with dyadic predecessor order `2 ^ t`
(`7 ≤ t ≤ a`), exclude a nontrivial unabsorbed successor factor `f > 1` dividing the geometric
sum `∑ i ∈ Finset.range m, (2 ^ (2 ^ a)) ^ i`. -/
def H2 : Prop :=
  ∀ k t a m C g f : ℕ, 7 ≤ t → t ≤ a → 1 < m → Odd m → k = 2 ^ a * m →
    255 ∣ k - 1 → (k % 9 = 4 ∨ k % 9 = 7) → 6 * (2 ^ t) ^ 2 ≤ k + 5 * 2 ^ t →
    (let A := (k - 1).gcd (2 ^ (2 ^ (t - 1)) - 1)
      ∃ B : ℕ, k - 1 = A * B ∧ 1 < B ∧ B ∣ 2 ^ (2 ^ (t - 1)) + 1 ∧
        2 ^ t ∣ A + 1 ∧ A.Coprime B) →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t → 2 ^ (2 ^ a) - 1 = (k - 1) * C →
    (k + 1) * (k ^ 2 + 1) = g * f → g ∣ C → 1 < f → g.Coprime f →
    (∀ q : ℕ, q.Prime → q ∣ f → ¬ orderOf (2 : ZMod q) ∣ 2 ^ a) →
    ¬ f ∣ ∑ i ∈ Finset.range m, (2 ^ (2 ^ a)) ^ i

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R3.H2 := by
  intro h1 h2 k hk hdiv
  obtain ⟨a, m, hm_odd, hk_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hk_eq
    subst hk_eq
    exact ⟨a, dvd_refl _, hdiv⟩
  have hm_gt1 : 1 < m := by
    by_contra! hh; interval_cases m <;> simp_all
  have h4k : 4 ∣ k := four_dvd_of_divisibility hk hdiv
  have hminus : k - 1 ∣ 2 ^ k - 1 := sub_one_dvd_of_divisibility hdiv
  have hplus : k + 1 ∣ 2 ^ k - 1 := add_one_dvd_of_divisibility hk.le hdiv
  have hsq : k ^ 2 + 1 ∣ 2 ^ k - 1 := sq_add_one_dvd_of_divisibility hk.le hdiv
  let d := orderOf (2 : ZMod (k - 1))
  have hdk : d ∣ k := (order_test (k - 1) k).mpr hminus
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
  have hc_k : (k - 1).Coprime k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk.le]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  -- Step 1: Use H1 to prove d = 2 ^ t:
  have hpow : d = 2 ^ d.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hd_pos.ne'
    intro p hp hpd
    by_contra hp2_ne
    obtain ⟨q, hq, hqk, hqpe⟩ := prime_order_witness (by omega : 0 < k) hc_k hminus hp
      (by decide : 0 < 1) (by simpa using hpd : p ^ 1 ∣ d)
    have hp_ord : p ∣ orderOf (2 : ZMod q) := by simpa using hqpe
    have hqk_ord : orderOf (2 : ZMod q) ∣ k := (order_test q k).mpr (hqk.trans hminus)
    have hpk : p ∣ k := hp_ord.trans hqk_ord
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h4pk : 4 * p ∣ k := by
      have hcop4p : (4 : ℕ).Coprime p :=
        (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by
          intro hd2; have := Nat.le_of_dvd (by decide : 0 < 2) hd2; omega))).pow_left 2
      exact hcop4p.mul_dvd_of_dvd_of_dvd h4k hpk
    have hq2_ne : q ≠ 2 := by
      rintro rfl
      have h2_k1 : 2 ∣ k - 1 := hqk
      obtain ⟨w, hw⟩ := h4k
      omega
    have hq_odd : Odd q := hq.odd_of_ne_two hq2_ne
    let : Fact q.Prime := ⟨hq⟩
    have h2q_ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod_of_odd_prime hq hq2_ne
    have hp_q1 : p ∣ q - 1 := hp_ord.trans (ZMod.orderOf_dvd_card_sub_one h2q_ne)
    have h2_q1 : 2 ∣ q - 1 := by obtain ⟨w, hw⟩ := hq_odd; omega
    have hcop2p : (2 : ℕ).Coprime p :=
      Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by
        intro hd2; have := Nat.le_of_dvd (by decide : 0 < 2) hd2; omega))
    have h2p_q1 : 2 * p ∣ q - 1 := hcop2p.mul_dvd_of_dvd_of_dvd h2_q1 hp_q1
    set b := (k - 1) / q
    have hqb : q * b = k - 1 := Nat.mul_div_cancel' hqk
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) hq.pos
    have h2p_b1 : 2 * p ∣ b + 1 := by
      have h2pk : 2 * p ∣ k := (Nat.mul_dvd_mul_right (by decide : 2 ∣ 4) p).trans h4pk
      have hqmod : q ≡ 1 [MOD 2 * p] := (Nat.modEq_of_dvd' hq.pos h2p_q1).symm
      have hbmod : q * b + 1 ≡ b + 1 [MOD 2 * p] := by simpa using (hqmod.mul_right b).add_right 1
      have hkmod : q * b + 1 ≡ 0 [MOD 2 * p] := by
        rw [show q * b + 1 = k by omega]; exact Nat.modEq_zero_iff_dvd.mpr h2pk
      exact Nat.modEq_zero_iff_dvd.mp (hbmod.symm.trans hkmod)
    have hq_ge : 2 * p + 1 ≤ q := by have := Nat.le_of_dvd (by have := hq.two_le; omega) h2p_q1; omega
    have hb_ge : 2 * p - 1 ≤ b := by have := Nat.le_of_dvd (by omega) h2p_b1; omega
    have hk_ge4p2 : 4 * p ^ 2 ≤ k := by
      have hmul : (2 * p + 1) * (2 * p - 1) ≤ q * b := Nat.mul_le_mul hq_ge hb_ge
      have hprod : (2 * p + 1) * (2 * p - 1) = 4 * p ^ 2 - 1 := by
        zify [show 1 ≤ 2 * p by omega, show 1 ≤ 4 * p ^ 2 by nlinarith]; ring
      omega
    have hk_gt36 : 36 < k := by
      have h36_le : 36 ≤ k := by nlinarith only [hp3, hk_ge4p2]
      by_contra! hle36
      have hk36 : k = 36 := by omega
      subst hk36
      have hpow36 : (2 : ZMod (36 ^ 2 + 1)) ^ 36 = 1 := pow_two_eq_one_of_dvd hsq
      exact absurd hpow36 (by decide)
    have hq1_upgrade : q % 4 = 1 → 4 * p ∣ q - 1 ∧ 4 * p ∣ b + 1 ∧ 16 * p ^ 2 ≤ k := by
      intro hq4
      have h4_q1 : 4 ∣ q - 1 := by omega
      have hcop4p : (4 : ℕ).Coprime p := hcop2p.pow_left 2
      have h4p_q1 : 4 * p ∣ q - 1 := hcop4p.mul_dvd_of_dvd_of_dvd h4_q1 hp_q1
      have hqmod4 : q ≡ 1 [MOD 4 * p] := (Nat.modEq_of_dvd' hq.pos h4p_q1).symm
      have hbmod4 : q * b + 1 ≡ b + 1 [MOD 4 * p] := by simpa using (hqmod4.mul_right b).add_right 1
      have hkmod4 : q * b + 1 ≡ 0 [MOD 4 * p] := by
        rw [show q * b + 1 = k by omega]; exact Nat.modEq_zero_iff_dvd.mpr h4pk
      have h4p_b1 : 4 * p ∣ b + 1 := Nat.modEq_zero_iff_dvd.mp (hbmod4.symm.trans hkmod4)
      have hq_ge4 : 4 * p + 1 ≤ q := by
        have := Nat.le_of_dvd (by have := hq.two_le; omega) h4p_q1; omega
      have hb_ge4 : 4 * p - 1 ≤ b := by have := Nat.le_of_dvd (by omega) h4p_b1; omega
      have hk_ge16 : 16 * p ^ 2 ≤ k := by
        have hmul : (4 * p + 1) * (4 * p - 1) ≤ q * b := Nat.mul_le_mul hq_ge4 hb_ge4
        have hprod : (4 * p + 1) * (4 * p - 1) = 16 * p ^ 2 - 1 := by
          zify [show 1 ≤ 4 * p by omega, show 1 ≤ 16 * p ^ 2 by nlinarith]; ring
        omega
      exact ⟨h4p_q1, h4p_b1, hk_ge16⟩
    exact hp2_ne (h1 k q p hk_gt36 h4pk hk_ge4p2 hq1_upgrade hdiv hq hqk hp h2p_q1 h2p_b1 hp_ord)
  set t := d.primeFactorsList.length
  have hord_eq : orderOf (2 : ZMod (k - 1)) = 2 ^ t := hpow
  have h2t_k : 2 ^ t ∣ k := hpow ▸ hdk
  -- Step 2: Eliminate t ≤ 6:
  by_cases ht4 : t ≤ 4
  · have hd16 : 2 ^ t ∣ 16 := pow_dvd_pow 2 ht4
    have hM16 : k - 1 ∣ 65535 := by
      have hdM : k - 1 ∣ 2 ^ (2 ^ t) - 1 := (order_test (k - 1) (2 ^ t)).mp (hord_eq ▸ dvd_refl _)
      obtain ⟨j, hj⟩ := hd16
      have hsub : 2 ^ (2 ^ t) - 1 ∣ (2 ^ (2 ^ t)) ^ j - 1 := Nat.sub_one_dvd_pow_sub_one _ j
      rw [← pow_mul, ← hj] at hsub
      exact hdM.trans hsub
    obtain ⟨s, hs⟩ := power_two_of_small_period hk hdiv hM16
    exact ⟨s, hs ▸ dvd_refl _, hs ▸ hdiv⟩
  by_cases ht5 : t = 5
  · obtain ⟨s, hs⟩ := elim_t5 hk (ht5 ▸ hord_eq) (ht5 ▸ h2t_k) hplus
    exact ⟨s, hs ▸ dvd_refl _, hs ▸ hdiv⟩
  by_cases ht6 : t = 6
  · obtain ⟨s, hs⟩ := elim_t6 hk (ht6 ▸ hord_eq) (ht6 ▸ h2t_k) hplus hsq
    exact ⟨s, hs ▸ dvd_refl _, hs ▸ hdiv⟩
  -- Step 3: Now 7 ≤ t ≤ a:
  have ht7 : 7 ≤ t := by omega
  have ht_le_a : t ≤ a := by
    have hcop_2m : (2 ^ t).Coprime m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd.not_two_dvd_nat).pow_left t
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp
      (hcop_2m.dvd_of_dvd_mul_right (hk_eq ▸ h2t_k))
  have h255 : 255 ∣ k - 1 := dvd_255_of_orderOf (by omega) hk hord_eq h2t_k
  have hmod9 : k % 9 = 4 ∨ k % 9 = 7 := by
    have h3 : 3 ∣ k - 1 := (by decide : 3 ∣ 255).trans h255
    have hnot9 : ¬ 9 ∣ k - 1 := by
      intro h9
      have hm := (order_test (k - 1) (2 ^ t)).mp (hord_eq ▸ dvd_refl _)
      have ho9 : orderOf (2 : ZMod 9) = 6 := (orderOf_eq_iff (by decide : 0 < 6)).mpr
        ⟨by decide, by intro j hj hh; interval_cases j <;> decide⟩
      have h6 := (order_test 9 (2 ^ t)).mpr (h9.trans hm)
      rw [ho9] at h6
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 6).trans h6))
    omega
  have hgap : 6 * (2 ^ t) ^ 2 ≤ k + 5 * 2 ^ t := h2_order_gap_uniform hk (by omega) hord_eq h2t_k
  have hlayer : (let A := (k - 1).gcd (2 ^ (2 ^ (t - 1)) - 1)
      ∃ B : ℕ, k - 1 = A * B ∧ 1 < B ∧ B ∣ 2 ^ (2 ^ (t - 1)) + 1 ∧
        2 ^ t ∣ A + 1 ∧ A.Coprime B) := by
    have hs : t = (t - 1) + 1 := by omega
    obtain ⟨B, h1b, h2b, h3b, h4b, h5b⟩ := remove_highest_layer hk (hs ▸ hord_eq) (hs ▸ h2t_k)
    exact ⟨B, h1b, h2b, h3b, hs.symm ▸ h4b, h5b⟩
  -- Step 4: Unitary split at 2 ^ a, closing the absorbed branch f = 1 automatically:
  have hk_dvd_2a : k - 1 ∣ 2 ^ (2 ^ a) - 1 := by
    have hdM : k - 1 ∣ 2 ^ (2 ^ t) - 1 := (order_test (k - 1) (2 ^ t)).mp (hord_eq ▸ dvd_refl _)
    obtain ⟨j, hj⟩ := (pow_dvd_pow 2 ht_le_a : 2 ^ t ∣ 2 ^ a)
    have hsub : 2 ^ (2 ^ t) - 1 ∣ (2 ^ (2 ^ t)) ^ j - 1 := Nat.sub_one_dvd_pow_sub_one _ j
    rw [← pow_mul, ← hj] at hsub
    exact hdM.trans hsub
  obtain ⟨C, hC_eq⟩ := hk_dvd_2a
  have hC : 2 ^ (2 ^ a) - 1 = (k - 1) * C := hC_eq
  let B_succ := (k + 1) * (k ^ 2 + 1)
  have hAB : (k - 1) * B_succ ∣ 2 ^ (2 ^ a * m) - 1 := by
    dsimp [B_succ]
    rw [quartic_factors hk.le, ← hk_eq]
    exact hdiv
  have hBm : B_succ.Coprime m := by
    by_contra hnc
    obtain ⟨q, hq, hqB, hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hqk : q ∣ k := hk_eq ▸ hqm.trans (dvd_mul_left m (2 ^ a))
    rcases hq.dvd_mul.mp hqB with hh | hh
    · exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqk).mpr hh)
    · exact hq.not_dvd_one ((Nat.dvd_add_iff_right (hqk.trans (dvd_pow_self k (by decide : 2 ≠ 0)))).mpr hh)
  obtain ⟨g, f, hBf, hgC, hfS, hcop_gf, hlocal_f⟩ := unitary_split hC hAB (by omega) hBm
  by_cases hf1 : f = 1
  · -- Absorbed branch: f = 1 closes R3.H2 immediately at h = a!
    refine ⟨a, ⟨m, hk_eq⟩, ?_⟩
    rw [← quartic_factors hk.le]
    change (k - 1) * B_succ ∣ 2 ^ (2 ^ a) - 1
    rw [hBf, hf1, mul_one, hC]
    exact Nat.mul_dvd_mul_left (k - 1) hgC
  · have hf_gt1 : 1 < f := by
      by_contra! hh
      interval_cases f
      · simp only [mul_zero] at hBf
        have : 0 < B_succ := by dsimp [B_succ]; positivity
        omega
      · exact hf1 rfl
    exact False.elim (h2 k t a m C g f ht7 ht_le_a hm_gt1 hm_odd hk_eq h255 hmod9 hgap hlayer
      hord_eq hC hBf hgC hf_gt1 hcop_gf hlocal_f hfS)

end OMA.R_OeisA1146_conjecture_R3_H2_R1
