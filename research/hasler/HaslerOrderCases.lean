import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import HaslerOrderInterface

namespace HaslerOrderCases

private def products : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => products ps ++ (products ps).map (p * ·)

private theorem mem_products_of_dvd (ps : List ℕ) (primes : ∀ p ∈ ps, Nat.Prime p)
    {n : ℕ} (hd : n ∣ ps.prod) : n ∈ products ps := by
  induction ps generalizing n with
  | nil => simpa [products] using hd
  | cons p ps ih =>
    obtain ⟨x, y, hx, hy, rfl⟩ := dvd_mul.mp (show n ∣ p * ps.prod from hd)
    have hy' := ih (fun q hq => primes q (List.mem_cons_of_mem _ hq)) hy
    have hp := primes p (by simp)
    rcases (Nat.dvd_prime hp).mp hx with rfl | rfl
    · simp [products, hy']
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨y, hy', rfl⟩

private def factors64 : List ℕ := [3, 5, 17, 257, 641, 65537, 6700417]

private theorem primes64 : ∀ p ∈ factors64, Nat.Prime p := by
  intro p hp
  simp only [factors64, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def candidates : List ℕ :=
  [256, 65536, 163456, 16711936, 42007936, 1708606336, 4294967296,
   10712350336, 439111828096, 1095216660736, 2753074036096, 111976933376896,
   281470681808896, 28778071877862016, 71777214294589696, 18446744073709551616]

set_option maxRecDepth 10000 in
private theorem residue_certificate :
    (products factors64).all (fun n => (n+1)%32 != 0 || candidates.contains (n+1)) = true := by decide

/-- Only the quadratic-successor order is needed once the period divides 64
and 32 divides the exponent. The certificate ranges over 128 divisors. -/
theorem classification_at_period_dividing_64 {k : ℕ} (hk : 1 < k) (h32 : 32 ∣ k)
    (hm : k - 1 ∣ 2 ^ 64 - 1) (hq : orderOf (2 : ZMod (k^2+1)) ∣ k) :
    ∃ s : ℕ, k = 2 ^ s := by
  have hd : k-1 ∣ factors64.prod := by
    rw [show factors64.prod = 2^64-1 by decide]
    exact hm
  have hl := List.all_eq_true.mp residue_certificate _ (mem_products_of_dvd _ primes64 hd)
  have heq : k-1+1 = k := Nat.sub_add_cancel hk.le
  have hzin := Nat.mod_eq_zero_of_dvd h32
  have hc : k ∈ candidates := by simpa [heq, hzin] using hl
  have hz : (2 : ZMod (k^2+1)) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hq
  clear hk h32 hm hq hd hl heq hzin
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact ⟨8, rfl⟩
    | exact ⟨16, rfl⟩
    | exact ⟨32, rfl⟩
    | exact ⟨64, rfl⟩
    | exfalso
      reduce_mod_char at hz
      revert hz
      decide

theorem reduction_H2_exponents_five_and_six {k t : ℕ} (hk : 1 < k) (ht5 : 5 ≤ t)
    (ht6 : t ≤ 6) (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hq : orderOf (2 : ZMod (k^2+1)) ∣ k) : ∃ s : ℕ, k = 2^s := by
  apply classification_at_period_dividing_64 hk ((pow_dvd_pow 2 ht5).trans hdk) _ hq
  have ho : orderOf (2 : ZMod (k-1)) ∣ 64 := hd ▸ pow_dvd_pow 2 ht6
  have he := orderOf_dvd_iff_pow_eq_one.mp ho
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow 64 2 (by decide))).mp
  apply (ZMod.natCast_eq_natCast_iff 1 (2^64) (k-1)).mp
  simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using he.symm

private def factors128 := factors64 ++ [274177, 67280421310721]
private def factors256 := factors128 ++ [59649589127497217, 5704689200685129054721]
private def factors512 := factors256 ++
  [1238926361552897, 93461639715357977769163558199606896584051237541638188580280321]

private theorem primes128 : ∀ p ∈ factors128, Nat.Prime p := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact primes64 p h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact HaslerPartial.prime_67280421310721

private theorem primes256 : ∀ p ∈ factors256, Nat.Prime p := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact primes128 p h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact HaslerPartial.prime_59649589127497217
    · exact HaslerPartial.prime_5704689200685129054721

private theorem primes512 : ∀ p ∈ factors512, Nat.Prime p := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact primes256 p h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact HaslerPartial.prime_1238926361552897
    · exact HaslerPartial.prime_93461639715357977769163558199606896584051237541638188580280321

/-- A structurally recursive radix-16 power for closed kernel certificates.
The base case is exact for every exponent, independently of the fuel. -/
private def residue (m : ℕ) : ℕ → ℕ → ℕ
  | 0, e => 2^e % m
  | f+1, e => if e = 0 then 1 % m else
      ((residue m f (e/16))^16 * 2^(e%16)) % m

private theorem residue_eq (m f e : ℕ) : residue m f e = 2^e % m := by
  induction f generalizing e with
  | zero => rfl
  | succ f ih =>
    by_cases he : e = 0
    · simp [residue, he]
    · simp [residue, he, ih, ← ZMod.natCast_eq_natCast_iff', ← pow_mul, ← pow_add, Nat.div_add_mod']

private def periodTest (d n : ℕ) : Bool :=
  let k := n+1
  k % d != 0 || 2^k.log2 == k || residue (k^2+1) (d/4+1) k != 1

private theorem classify_period {ps : List ℕ} {k d : ℕ}
    (hps : ∀ p ∈ ps, Nat.Prime p) (cert : (products ps).all (periodTest d) = true)
    (hk : 1 < k) (hd : d ∣ k) (hm : k-1 ∣ ps.prod)
    (hq : orderOf (2 : ZMod (k^2+1)) ∣ k) : ∃ s : ℕ, k = 2^s := by
  have hc := List.all_eq_true.mp cert _ (mem_products_of_dvd ps hps hm)
  have hz := orderOf_dvd_iff_pow_eq_one.mp hq
  have hres : residue (k^2+1) (d/4+1) k = 1 := by
    have hpos : 0 < k^2 := by positivity
    rw [residue_eq, ← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat, hz, ZMod.val_one'' (by omega)]
  exact ⟨k.log2, Eq.symm (by
    simpa [periodTest, Nat.sub_add_cancel hk.le, Nat.mod_eq_zero_of_dvd hd, hres] using hc)⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1024

private theorem cert128 : (products factors128).all (periodTest 128) = true := by decide
private theorem cert256 : (products factors256).all (periodTest 256) = true := by decide
private theorem cert512 : (products factors512).all (periodTest 512) = true := by decide

/-- The quadratic successor suffices for all H2 exponents through nine,
with unrestricted size and two-adic valuation of k. -/
theorem reduction_H2_through_nine {k t : ℕ} (hk : 1 < k) (ht5 : 5 ≤ t)
    (ht9 : t ≤ 9) (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hq : orderOf (2 : ZMod (k^2+1)) ∣ k) : ∃ s : ℕ, k = 2^s := by
  by_cases ht : t ≤ 6
  · exact reduction_H2_exponents_five_and_six hk ht5 ht hd hdk hq
  have h7 : 7 ≤ t := by omega
  have hm := HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order hd (le_refl t)
  interval_cases t
  · exact classify_period primes128 cert128 hk hdk (by exact hm) hq
  · exact classify_period primes256 cert256 hk hdk (by exact hm) hq
  · exact classify_period primes512 cert512 hk hdk (by exact hm) hq

/-- Test all residues of the dyadic orbit at the divisors that can occur
as gcd(k-1, 2^256-1) when 512 divides k. -/
private def cofactorTest (g : ℕ) : Bool :=
  (g+1)%512 != 0 || (65535 ≤ g && (List.range 256).all fun j =>
    let r := 2^j % g
    r != 0 && (r == 1 || r%2 == 0 || 65536 < r))

private theorem cofactor_certificate :
    (products factors256).all cofactorTest = true := by decide

/-- An unbounded H2 classification: any odd part through 65536 forces k
to be a power of two. Only the orbit of at most 256 residues is used
at each eligible divisor, regardless of the exponent a. -/
theorem reduction_H2_odd_part_le_65536 {k t a m : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (hkm : k = 2^a*m) (hm : Odd m) (hmle : m ≤ 65536)
    (hord : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hplus : orderOf (2 : ZMod (k+1)) ∣ k) (hsq : orderOf (2 : ZMod (k^2+1)) ∣ k) :
    ∃ s : ℕ, k = 2^s := by
  by_cases ht9 : t ≤ 9
  · exact reduction_H2_through_nine hk ht ht9 hord hdk hsq
  have h512 : 512 ∣ k := (pow_dvd_pow 2 (by omega : 9 ≤ t)).trans hdk
  have h := (HaslerOrderInterface.admissible_iff_three_orders hk
    ((by decide : 2 ∣ 512).trans h512)).mpr ⟨hord ▸ hdk,hplus,hsq⟩
  let g := (k-1).gcd (2^256-1)
  have hd : g ∣ factors256.prod := by exact Nat.gcd_dvd_right (k-1) (2^256-1)
  have hcon := HaslerPartial.predecessor_dyadic_gcd_congruence hk h hord 8
  change g%512 = (k-1)%512 at hcon
  have hz := Nat.mod_eq_zero_of_dvd h512
  have hgmod : (g+1)%512 = 0 := by omega
  have hg := List.all_eq_true.mp cofactor_certificate _ (mem_products_of_dvd _ primes256 hd)
  simp only [cofactorTest, hgmod, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨j,hj,hres⟩ := HaslerOrderInterface.cofactor_orbit hk.le hkm
    (Nat.gcd_dvd_left (k-1) (2^256-1)) (Nat.gcd_dvd_right (k-1) (2^256-1))
    (by decide)
  change m%g = 2^j%g at hres
  have hjr := List.all_eq_true.mp hg.2 _ (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, ← hres] at hjr
  obtain ⟨v,hv⟩ := hm
  have hgl := hg.1
  have hmlt : m < g := by
    by_contra! hh
    have heq : m = g := by omega
    exact hjr.1 (by rw [heq, Nat.mod_self])
  rw [Nat.mod_eq_of_lt hmlt] at hjr
  have he : m = 1 := by omega
  exact ⟨a, by simpa only [he, mul_one] using hkm⟩

/-- Joint restrictions on every putative counterexample to step H2. -/
theorem remaining_H2_cases {k t a m : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (hkm : k = 2^a*m) (hm : Odd m)
    (hord : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hplus : orderOf (2 : ZMod (k+1)) ∣ k) (hsq : orderOf (2 : ZMod (k^2+1)) ∣ k)
    (hnot : ¬ ∃ s : ℕ, k = 2^s) :
    10 ≤ t ∧ 65537 ≤ m ∧ m%255 ∈ ([1,2,4,8,16,32,64,128] : List ℕ) := by
  refine ⟨?_, ?_, HaslerOrderInterface.cofactor_residue_of_H2 hk ht hkm hord hdk hplus hsq⟩
  · by_contra! hn
    exact hnot (reduction_H2_through_nine hk ht (by omega) hord hdk hsq)
  · by_contra! hn
    exact hnot (reduction_H2_odd_part_le_65536 hk ht hkm hm (by omega) hord hdk hplus hsq)

/-- Restrictions on a counterexample to the original Hasler conjecture,
with no hypotheses from a proposed reduction. -/
theorem counterexample_alternatives {k : ℕ} (hk : 1 < k) (h : k^4-1 ∣ 2^k-1)
    (hfail : ¬ ∃ n : ℕ, 2 ≤ n ∧ k = 2^(2^n)) :
    (∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ k ∧ q.Prime ∧ q ∣ k-1 ∧
      p ∣ orderOf (2 : ZMod q) ∧ 12*p^2 ≤ k+4*p) ∨
    (∃ t a m : ℕ, orderOf (2 : ZMod (k-1)) = 2^t ∧ k = 2^a*m ∧ Odd m ∧
      10 ≤ t ∧ 65537 ≤ m ∧ m%255 ∈ ([1,2,4,8,16,32,64,128] : List ℕ)) := by
  have hn : ¬ ∃ s : ℕ, k = 2^s := by
    rintro ⟨s,rfl⟩
    obtain ⟨n,hn,hs⟩ := HaslerPartial.classification_of_power_two h
    exact hfail ⟨n,hn,congrArg (fun j => (2:ℕ)^j) hs⟩
  have h2 := even_iff_two_dvd.mp (HaslerPartial.even_of_divisibility hk h)
  obtain ⟨hdk,hplus,hsq⟩ := (HaslerOrderInterface.admissible_iff_three_orders hk h2).mp h
  let d := orderOf (2 : ZMod (k-1))
  by_cases hmixed : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ d
  · left
    obtain ⟨p,hp,hp2,hpd⟩ := hmixed
    have hc : (k-1).Coprime k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk.le]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hp1 : p^1 ∣ d := by simpa using hpd
    obtain ⟨q,hq,hqk,hqo⟩ := HaslerPartial.prime_order_witness (by omega : 0 < k) hc
      (HaslerPartial.sub_one_dvd_of_divisibility h) hp (by decide : 0 < 1) hp1
    have hgap := HaslerPartial.odd_prime_power_predecessor_gap_general hk hp hp2
      (by decide : 0 < 1) h hp1
    exact ⟨p,q,hp,hp2,hpd.trans hdk,hq,hqk,by simpa using hqo,by simpa using hgap⟩
  · right
    let t := d.primeFactorsList.length
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
    have ht : d = 2^t := Nat.eq_prime_pow_of_unique_prime_dvd hpos.ne' (by
      intro p hp hpd
      by_contra hp2
      exact hmixed ⟨p,hp,hp2,hpd⟩)
    have ht5 : 5 ≤ t := by
      by_contra! ht4
      have hz := HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order (s := 4) ht (by omega)
      exact hn (HaslerPartial.power_two_of_small_period hk h (by exact hz))
    obtain ⟨a,m,hm,hkm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
    exact ⟨t,a,m,ht,hkm,hm,remaining_H2_cases hk ht5 hkm hm ht (ht ▸ hdk) hplus hsq hn⟩

/-- At the first odd cofactor above the cutoff, even the gcd for period
512 takes an eligible value along an infinite progression of exponents.
This identifies the limit of that gcd test alone. -/
theorem first_odd_cofactor_gcd (v : ℕ) :
    (65537*2^(512*v+15)-1).gcd (2^512-1) = 65535 := by
  let N : ℕ := 2^512-1
  have hper : (2:ℕ)^512 ≡ 1 [MOD N] :=
    (Nat.modEq_of_dvd' (Nat.one_le_pow 512 2 (by decide)) (dvd_refl N)).symm
  have hpow : (2:ℕ)^(512*v+15) ≡ 2^15 [MOD N] := by
    rw [pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (hper.pow v).mul_right (2^15)
  have he := (hpow.mul_left 65537).sub
    (show 1 ≤ 65537*2^(512*v+15) from Nat.mul_pos (by decide) (pow_pos (by decide) _))
    (by decide : 1 ≤ 65537*2^15) (Nat.ModEq.rfl : 1 ≡ 1 [MOD N])
  exact he.gcd_eq.trans (by decide)

end HaslerOrderCases

#print axioms HaslerOrderCases.classification_at_period_dividing_64
#print axioms HaslerOrderCases.reduction_H2_exponents_five_and_six
#print axioms HaslerOrderCases.reduction_H2_through_nine
#print axioms HaslerOrderCases.reduction_H2_odd_part_le_65536
#print axioms HaslerOrderCases.remaining_H2_cases
#print axioms HaslerOrderCases.counterexample_alternatives
#print axioms HaslerOrderCases.first_odd_cofactor_gcd
