import HaslerOrderInterface
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Factorization.LCM

namespace HaslerNeighborOrderWitness
open private order_test from HaslerOrderInterface


private theorem coprimeDyadic {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (e j : ℕ) :
    (p^e).Coprime (2^j) :=
  (((Nat.coprime_primes hp Nat.prime_two).2 hp2).pow_left e).pow_right j

private theorem cross {M : Type*} [Monoid M] {x y : M} {a b p e : ℕ}
    (h : x^a=y^b) (hpa : (p^e).Coprime a) (hd : p^e∣orderOf x) :
    p^e∣orderOf y := by
  apply hpa.dvd_of_dvd_mul_left
  apply hd.trans
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_mul,h,←pow_mul,mul_comm b _,pow_mul,pow_orderOf_eq_one,one_pow]

/-- At all divisors of the quadratic successor both adjacent bases have
the same odd-primary order components as two. -/
theorem adjacent {n k p e : ℕ} (hk : 1≤k) (hn : n∣k^2+1)
    (hp : p.Prime) (hp2 : p≠2) :
    (p^e∣orderOf ((k-1:ℕ):ZMod n) ↔ p^e∣orderOf (2:ZMod n)) ∧
    (p^e∣orderOf ((k+1:ℕ):ZMod n) ↔ p^e∣orderOf (2:ZMod n)) := by
  have hh := (ZMod.natCast_eq_zero_iff _ n).mpr hn
  push_cast at hh
  have hk4 : (k:ZMod n)^4=1 := by
    calc (k:ZMod n)^4=((k:ZMod n)^2)^2 := by ring
         _=1 := by rw [show (k:ZMod n)^2=-1 by linear_combination hh]; ring
  have plus : (((k+1:ℕ):ZMod n))^8=(2:ZMod n)^4 := by
    push_cast
    calc ((k:ZMod n)+1)^8=(((k:ZMod n)+1)^2)^4 := by ring
         _=(2:ZMod n)^4 := by
           rw [show ((k:ZMod n)+1)^2=2*k by linear_combination hh,mul_pow,hk4,mul_one]
  have minus : (((k-1:ℕ):ZMod n))^8=(2:ZMod n)^4 := by
    rw [Nat.cast_sub hk,Nat.cast_one]
    calc ((k:ZMod n)-1)^8=(((k:ZMod n)-1)^2)^4 := by ring
         _=(2:ZMod n)^4 := by
           rw [show ((k:ZMod n)-1)^2=(-2)*k by linear_combination hh,mul_pow,hk4,mul_one]
           ring
  have c4 := coprimeDyadic hp hp2 e 2
  have c8 := coprimeDyadic hp hp2 e 3
  exact ⟨⟨cross minus c8,cross minus.symm c4⟩,⟨cross plus c8,cross plus.symm c4⟩⟩

private theorem primePowerLcm {p e a b : ℕ} (hp : p.Prime) (h : p^e∣a.lcm b) :
    p^e∣a ∨ p^e∣b := by
  rcases eq_or_ne a 0 with rfl|ha
  · exact Or.inl (dvd_zero _)
  rcases eq_or_ne b 0 with rfl|hb
  · exact Or.inr (dvd_zero _)
  have he := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb)).mp h
  rw [Nat.factorization_lcm ha hb,Finsupp.sup_apply] at he
  rcases le_max_iff.mp he with H|H
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization ha).mpr H)
  · exact Or.inr ((hp.pow_dvd_iff_le_factorization hb).mpr H)

private theorem factorWitness {M ι : Type*} [CommMonoid M] {p e : ℕ}
    (hp : p.Prime) (he : 0<e) (f : ι→M) (S : Finset ι)
    (h : p^e∣orderOf (∏ i∈S,f i)) : ∃ i∈S, p^e∣orderOf (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,orderOf_one,Nat.dvd_one] at h
    exact ((one_lt_pow₀ hp.one_lt he.ne').ne' h).elim
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj] at h
    rcases primePowerLcm hp (h.trans (Commute.all _ _).orderOf_mul_dvd_lcm) with H|H
    · exact ⟨j,Finset.mem_insert_self ..,H⟩
    · obtain ⟨i,hi,hp⟩ := ih H
      exact ⟨i,Finset.mem_insert_of_mem hi,hp⟩

private theorem weighted {M : Type*} [Monoid M] {x : M} {p e a : ℕ}
    (hp : p.Prime) (he : 0<e) (ha : a≠0) (hd : p^e∣orderOf (x^a)) :
    p^(e+a.factorization p)∣orderOf x := by
  rcases eq_or_ne (orderOf x) 0 with hz|hz
  · rw [hz]; exact dvd_zero _
  rw [orderOf_pow' _ ha] at hd
  have hg := Nat.gcd_dvd_left (orderOf x) a
  have hd0 : orderOf x / (orderOf x).gcd a ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hg)
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hz))).ne'
  have ht := (hp.pow_dvd_iff_le_factorization hd0).mp hd
  rw [Nat.factorization_div hg,Finsupp.tsub_apply,Nat.factorization_gcd hz ha,Finsupp.inf_apply] at ht
  apply (hp.pow_dvd_iff_le_factorization hz).mpr
  omega

/-- Some prime factor of the base carries the entire requested prime
power of the order. A repeated prime factor must pay its multiplicity's
additional p-adic valuation in the order of its own residue. -/
theorem weighted_factor {a n p e : ℕ} (ha : 0<a) (hp : p.Prime) (he : 0<e)
    (h : p^e∣orderOf (a:ZMod n)) :
    ∃ r : ℕ, r.Prime ∧ r∣a ∧ p^(e+(a.factorization r).factorization p)∣orderOf (r:ZMod n) := by
  have hh : (∏ r∈a.primeFactors, (r:ZMod n)^(a.factorization r))=(a:ZMod n) := by
    have hh : (∏ r∈a.primeFactors, r^(a.factorization r))=a := Nat.prod_factorization_pow_eq_self ha.ne'
    simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun v : ℕ => (v:ZMod n)) hh
  obtain ⟨r,hr,hh'⟩ := factorWitness hp he (fun r : ℕ => (r:ZMod n)^(a.factorization r))
    a.primeFactors (hh ▸ h)
  obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
  have hn : a.factorization r≠0 := Finsupp.mem_support_iff.mp hr
  exact ⟨r,hrp,hrd,weighted hp he hn hh'⟩

/-- An odd-order witness on the quadratic successor forces distinct
prime-base witnesses on both adjacent integers, with their valuations. -/
theorem paired {n k p e : ℕ} (hk : 1<k) (hk2 : 2∣k) (hn : n∣k^2+1)
    (hp : p.Prime) (hp2 : p≠2) (he : 0<e) (hd : p^e∣orderOf (2:ZMod n)) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧ r∣k-1 ∧ s∣k+1 ∧
      p^(e+((k-1).factorization r).factorization p)∣orderOf (r:ZMod n) ∧
      p^(e+((k+1).factorization s).factorization p)∣orderOf (s:ZMod n) := by
  have H := adjacent (e:=e) hk.le hn hp hp2
  obtain ⟨r,hr,hrd,hrp⟩ := weighted_factor (by omega : 0<k-1) hp he (H.1.mpr hd)
  obtain ⟨s,hs,hsd,hsp⟩ := weighted_factor (by omega : 0<k+1) hp he (H.2.mpr hd)
  refine ⟨r,s,hr,hs,?_,hrd,hsd,hrp,hsp⟩
  rintro rfl
  have hh : r∣2 := by simpa [show k+1-(k-1)=2 by omega] using Nat.dvd_sub hsd hrd
  have h2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hh
  subst r
  omega


/-- When the order uses the entire p-part of q−1, a base carrying that
order cannot be a p-th power modulo q. -/
theorem no_root_at_full_order {p e q a : ℕ} (hp : p.Prime) (he : 0<e)
    (hq : q.Prime) (ha : ¬q∣a) (hd : p^e∣orderOf (a:ZMod q))
    (hs : ¬p^(e+1)∣q-1) : ¬∃ y : ZMod q, (a:ZMod q)=y^p := by
  letI : Fact q.Prime := ⟨hq⟩
  rintro ⟨y,hy⟩
  rw [hy] at hd
  have hh := weighted hp he hp.ne_zero hd
  rw [Nat.Prime.factorization_self hp] at hh
  apply hs
  apply hh.trans
  apply ZMod.orderOf_dvd_card_sub_one
  intro hz
  rw [hz,zero_pow hp.ne_zero] at hy
  exact ha ((ZMod.natCast_eq_zero_iff _ _).mp hy)

/-- Full Hasler/H2 bridge. An odd prime power of the global quadratic
order occurs at one prime q, with predecessor and successor witnesses
r and s that retain their respective base-two period tests. -/
theorem h2 {p e k t : ℕ} (hk : 1<k) (hk2 : 2∣k)
    (hd : orderOf (2:ZMod (k-1))=2^t)
    (hl : orderOf (2:ZMod (k+1))∣k) (hqtest : orderOf (2:ZMod (k^2+1))∣k)
    (hp : p.Prime) (hp2 : p≠2) (he : 0<e) (hg : p^e∣orderOf (2:ZMod (k^2+1))) :
    ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ r≠s ∧ q∣k^2+1 ∧ r∣k-1 ∧ s∣k+1 ∧
      p^e∣orderOf (2:ZMod q) ∧ orderOf (2:ZMod r)∣2^t ∧ orderOf (2:ZMod s)∣k ∧
      p^(e+((k-1).factorization r).factorization p)∣orderOf (r:ZMod q) ∧
      p^(e+((k+1).factorization s).factorization p)∣orderOf (s:ZMod q) := by
  have hc : (k^2+1).Coprime k := by
    by_contra hn
    obtain ⟨b,hb,hbn,hbk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hh : b∣1 := (Nat.dvd_add_iff_right (hbk.trans (dvd_pow_self k (by decide : 2≠0)))).mpr hbn
    exact hb.not_dvd_one hh
  obtain ⟨q,hq,hqn,hqo⟩ := HaslerPartial.prime_order_witness (by omega : 0<k) hc
    ((order_test _ _).mp hqtest) hp he hg
  obtain ⟨r,s,hr,hs,hrs,hrd,hsd,hrp,hsp⟩ := paired hk hk2 hqn hp hp2 he hqo
  exact ⟨q,r,s,hq,hr,hs,hrs,hqn,hrd,hsd,hqo,
    (order_test r _).mpr (hrd.trans ((order_test _ _).mp (hd ▸ dvd_refl _))),
    (order_test s _).mpr (hsd.trans ((order_test _ _).mp hl)),hrp,hsp⟩

end HaslerNeighborOrderWitness
#print axioms HaslerNeighborOrderWitness.paired

#print axioms HaslerNeighborOrderWitness.h2
#print axioms HaslerNeighborOrderWitness.no_root_at_full_order
