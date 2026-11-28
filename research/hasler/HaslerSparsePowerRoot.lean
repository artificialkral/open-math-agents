import HaslerPowerResidue
import Batteries.Tactic.OpenPrivate

namespace HaslerSparsePowerRoot
open private order_test from HaslerOrderInterface

private abbrev layer (n r p j : ℕ) := n.gcd (2^(r*p^j)-1)

/-- A strict increase of a coprime Mersenne gcd introduces a new prime:
an old prime already occurred with its full valuation. -/
theorem new_prime {n u v : ℕ} (hn : 0<n) (hv : 0<v) (huv : u∣v) (hc : n.Coprime v)
    (hs : n.gcd (2^u-1) < n.gcd (2^v-1)) :
    (n.gcd (2^u-1)).primeFactors.card < (n.gcd (2^v-1)).primeFactors.card := by
  let A := n.gcd (2^u-1)
  let B := n.gcd (2^v-1)
  have hAn : A∣n := Nat.gcd_dvd_left _ _
  have hBn : B∣n := Nat.gcd_dvd_left _ _
  have hAM : A∣2^u-1 := Nat.gcd_dvd_right _ _
  have hBM : B∣2^v-1 := Nat.gcd_dvd_right _ _
  have hAB : A∣B := Nat.dvd_gcd hAn (hAM.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 huv))
  have hA0 : 0<A := Nat.gcd_pos_of_pos_left _ hn
  have hB0 : 0<B := Nat.gcd_pos_of_pos_left _ hn
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primeFactors_mono hAB hB0.ne',?_⟩
  intro hsame
  have hBA : B∣A := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q i hq hqi
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · simp
    have hqB := (dvd_pow_self q hi.ne').trans hqi
    have hqA := Nat.dvd_of_mem_primeFactors (hsame ▸ (hq.mem_primeFactors hqB hB0.ne') : q∈A.primeFactors)
    have hqv : ¬q∣v := fun h ↦ hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (hqB.trans hBn) h)
    have hfull := HaslerPartial.prime_power_dvd_mersenne_order hv hq hi hqv (hqi.trans hBM)
    have hord := (order_test q u).mpr (hqA.trans hAM)
    exact Nat.dvd_gcd (hqi.trans hBn) (hfull.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hord))
  exact (Nat.not_le_of_gt hs) (Nat.le_of_dvd hA0 hBA)

/-- Cutoffs for pairwise disjoint ranges of predecessor orders. -/
def cutoff (r P : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => cutoff r P t + r*P^(cutoff r P t) + 1

/-- At least w different prime factors are needed when the residue
−1 persists past the w-th cutoff and the complementary period is coprime. -/
theorem many_primes {n r p P a e w : ℕ} (hn : 0<n) (hr : 0<r) (hp : p.Prime) (hP : p≤P)
    (hea : e≤a) (hc : n.Coprime (r*p^a)) (hd : n∣2^(r*p^a)-1) (hres : p^e∣n+1)
    (hbig : cutoff r P w<e) : w≤n.primeFactors.card := by
  have hpbase : n.Coprime p := hc.coprime_dvd_right
    ((dvd_pow_self p (show a≠0 by omega)).trans (dvd_mul_left _ _))
  have lower {j : ℕ} (hj : j<e) : p^(j+1)≤layer n r p j+1 := by
    have H := HaslerPartial.gcd_mersenne_mod_prime_pow hn.ne' hr.ne' hp (lt_of_lt_of_le hj hea) hpbase hd
    have hD : p^(j+1)∣n+1 := (pow_dvd_pow p (by omega)).trans hres
    exact Nat.le_of_dvd (Nat.succ_pos _) (Nat.modEq_zero_iff_dvd.mp
      ((H.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hD)))
  have grow (t : ℕ) (ht : cutoff r P t<e) : t≤(layer n r p (cutoff r P t)).primeFactors.card := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      let i := cutoff r P t
      let j := cutoff r P (t+1)
      have hj : j<e := ht
      have heq : j=i+r*P^i+1 := rfl
      have hi : i<j := by omega
      have hlow := lower hj
      have hexp : r*p^i ≤ j := by
        have H := Nat.mul_le_mul_left r (Nat.pow_le_pow_left hP i)
        omega
      have hpow : 2^(r*p^i) < p^(j+1) := lt_of_le_of_lt
        (Nat.pow_le_pow_left hp.two_le (r*p^i)) (Nat.pow_lt_pow_right hp.one_lt (by omega))
      have hnum : 0<2^(r*p^i)-1 := by
        have H := one_lt_pow₀ (by decide : 1<2) (Nat.mul_pos hr (pow_pos hp.pos i)).ne'
        omega
      have hupp : layer n r p i ≤ 2^(r*p^i)-1 := Nat.le_of_dvd hnum (Nat.gcd_dvd_right _ _)
      have hlt : layer n r p i<layer n r p j := by omega
      have hu := mul_dvd_mul_left r (pow_dvd_pow p hi.le)
      have hneq := new_prime hn (Nat.mul_pos hr (pow_pos hp.pos j)) hu
        (hc.coprime_dvd_right (mul_dvd_mul_left r (pow_dvd_pow p (by omega : j≤a)))) hlt
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (lt_trans hi hj)) hneq)
  exact (grow w hbig).trans (Finset.card_le_card (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hn.ne'))

/-- For fixed cofactor c and a bounded number of distinct prime divisors
of s−1, both the prime base and the exponent of a Hasler square s² are
bounded. The cutoffs are explicit and independent of p. -/
theorem bounded {s c p e : ℕ} (hs : 1<s) (hp : p.Prime) (he : 0<e) (hshape : s=c*p^e)
    (hh : (s^2)^4-1∣2^(s^2)-1) :
    p≤2^(c^2) ∧ e≤cutoff (c^2) (2^(c^2)) ((s-1).primeFactors.card+1) := by
  have hc : 0<c := by
    by_contra! hz
    have hc0 : c=0 := by omega
    rw [hc0,zero_mul] at hshape
    omega
  have hn : 0<s-1 := by omega
  have hr := pow_pos hc 2
  have hE : s^2=c^2*p^(2*e) := by rw [hshape,mul_pow,←pow_mul,Nat.mul_comm e 2]
  have hcop : (s-1).Coprime (c^2*p^(2*e)) := by
    rw [←hE]
    apply Nat.Coprime.pow_right
    conv_rhs => rw [←Nat.sub_add_cancel hs.le]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdiv : s-1∣2^(c^2*p^(2*e))-1 := by
    rw [←hE]
    exact (Nat.sub_one_dvd_pow_sub_one s 8).trans (by simpa only [←pow_mul] using hh)
  have hsp : p^e∣s-1+1 := by rw [Nat.sub_add_cancel hs.le,hshape]; exact dvd_mul_left _ _
  have h0 := HaslerPartial.gcd_mersenne_mod_prime_pow (b:=0) hn.ne' hr.ne' hp (by omega : 0<2*e)
    (hcop.coprime_dvd_right ((dvd_pow_self p (by omega : 2*e≠0)).trans (dvd_mul_left _ _))) hdiv
  simp only [pow_zero,mul_one,zero_add,pow_one] at h0
  have hg := Nat.le_of_dvd (Nat.succ_pos _) (Nat.modEq_zero_iff_dvd.mp
    ((h0.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr ((dvd_pow_self p he.ne').trans hsp))))
  have hpow := one_lt_pow₀ (by decide : 1<2) hr.ne'
  have hu := Nat.le_of_dvd (by omega : 0<2^(c^2)-1) (Nat.gcd_dvd_right (s-1) (2^(c^2)-1))
  have hP : p≤2^(c^2) := by omega
  refine ⟨hP,?_⟩
  by_contra! H
  have hcard := many_primes hn hr hp hP (by omega : e≤2*e) hcop hdiv hsp H
  omega

/-- For a prescribed sparsity bound w, every admissible root occurs in
an explicit finite interval depending only on c and w. -/
theorem finite_interval {s c p e w : ℕ} (hs : 1<s) (hp : p.Prime) (he : 0<e) (hshape : s=c*p^e)
    (hh : (s^2)^4-1∣2^(s^2)-1) (hw : (s-1).primeFactors.card≤w) :
    s≤c*(2^(c^2))^(cutoff (c^2) (2^(c^2)) (w+1)) := by
  obtain ⟨hP,hE⟩ := bounded hs hp he hshape hh
  have mono : Monotone (cutoff (c^2) (2^(c^2))) :=
    monotone_nat_of_le_succ (fun i ↦ by dsimp only [cutoff]; omega)
  rw [hshape]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left hP e).trans
    (Nat.pow_le_pow_right (pow_pos (by decide : 0<2) _) (hE.trans (mono (by omega))))

#print axioms finite_interval
#print axioms new_prime
#print axioms many_primes
#print axioms bounded
end HaslerSparsePowerRoot