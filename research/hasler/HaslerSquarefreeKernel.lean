import HaslerSquareClassGCD

namespace HaslerSquarefreeKernel
open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- The odd primes occurring to odd multiplicity in a positive integer. -/
def kernelPrimes (s : ℕ) : Finset ℕ :=
  s.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (s.factorization p))

/-- Mersenne layers after removing every factor 2 and every factor p
from the base of the period. -/
def layer (s H j p : ℕ) : ℕ :=
  2^(H*(ordCompl[p] (ordCompl[2] s))^j)-1

/-- At a critical prime q one member of the odd squarefree kernel is
a quadratic nonresidue. The whole q-power survives after removing it
and trimming the dyadic part of the period to H. -/
theorem omitted {s q f i j w : ℕ} (hs : 0<s) (hf : 2≤f)
    (hq : q.Prime) (hi : 0 < i) (hqform : q-1=2*2^f*(2*w+1))
    (hqs : q^i ∣ s^(2^f)+1) (hper : s^(2^f)+1 ∣ 2^(s^j)-1) :
    ∃ p ∈ kernelPrimes s, ¬ IsSquare (q:ZMod p) ∧ ¬p∣q-1 ∧ q^i ∣ layer s (2^f) j p := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let H := (2:ℕ)^f
  let d := orderOf (2:ZMod q)
  have hH : 4∣H := pow_dvd_pow 2 hf
  have hQ : q=2*H*(2*w+1)+1 := by change q-1=2*H*(2*w+1) at hqform; have := hq.pos; omega
  obtain ⟨u,hu⟩ := hH
  have hq8 : q%8=1 := by rw [hQ,hu,show 2*(4*u)*(2*w+1)=8*(u*(2*w+1)) by ring]; omega
  have hq2 : q≠2 := by omega
  have htwo : (2:ZMod q) ≠ 0 := by
    intro hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hqdiv := (dvd_pow_self q hi.ne').trans hqs
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqdiv
  push_cast at hz
  have hsH : (s:ZMod q)^H = -1 := eq_neg_of_add_eq_zero_left hz
  have hhalf : q/2=H*(2*w+1) := by rw [hQ,show 2*H*(2*w+1)=2*(H*(2*w+1)) by ring]; omega
  have hsnz : (s:ZMod q)≠0 := by
    intro hh
    rw [hh,zero_pow (by dsimp [H]; positivity : H≠0)] at hsH
    exact one_ne_zero (by linear_combination hsH : (1:ZMod q)=0)
  have hns : ¬ IsSquare (s:ZMod q) := by
    intro hh
    have he := (ZMod.euler_criterion q hsnz).mp hh
    rw [hhalf,pow_mul,hsH,(show Odd (2*w+1) from ⟨w,rfl⟩).neg_one_pow] at he
    exact htwo (by linear_combination -he)
  have hpns : ∃ p ∈ s.primeFactors, ¬ IsSquare ((p:ZMod q)^s.factorization p) := by
    by_contra! hh
    have hcast := congrArg (fun n : ℕ => (n:ZMod q)) (Nat.prod_primeFactors_pow_factorization hs.ne')
    push_cast at hcast
    exact hns (hcast ▸ Finset.isSquare_prod _ hh)
  obtain ⟨p,hpm,hpn⟩ := hpns
  have hp := Nat.prime_of_mem_primeFactors hpm
  let : Fact p.Prime := ⟨hp⟩
  have hpnon : ¬ IsSquare (p:ZMod q) := fun hh => hpn (hh.pow _)
  have htwoSq := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
  have hp2 : p≠2 := by rintro rfl; exact hpnon htwoSq
  have hpo : Odd (s.factorization p) := Nat.not_even_iff_odd.mp (fun hh => hpn (hh.isSquare_pow _))
  have hqnons : ¬ IsSquare (q:ZMod p) := fun hh => hpnon
    ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=q) (q:=p) (by omega) hp2).mpr hh)
  have hmiss : ¬ p∣q-1 := by
    intro hd
    apply hqnons
    have he : (q : ZMod p)=1 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff q 1 p).mpr (Nat.modEq_of_dvd' hq.pos hd).symm
    rw [he]
    exact IsSquare.one
  refine ⟨p,Finset.mem_filter.mpr ⟨hpm,hp2,hpo⟩,hqnons,hmiss,?_⟩
  let t := ordCompl[2] s
  let c := ordCompl[p] t
  have hsc : s = 2^(s.factorization 2)*(p^(t.factorization p)*c) := by
    rw [show p^(t.factorization p)*c=t from Nat.ordProj_mul_ordCompl_eq_self _ _]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hdq : d∣q-1 := ZMod.orderOf_dvd_card_sub_one htwo
  have hdn : ¬p∣d := fun hh => hmiss (hh.trans hdq)
  have hd : d∣s^j := (order_test q _).mpr (hqdiv.trans hper)
  have hc := (hp.coprime_iff_not_dvd.mpr hdn).symm.pow_right (t.factorization p*j)
  have hdiv : d∣2^(s.factorization 2*j)*c^j := by
    apply hc.dvd_of_dvd_mul_right
    nth_rw 1 [hsc] at hd
    simpa only [mul_pow,←pow_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hd
  obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp hdiv
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  have hhalfd := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion q htwo).mp htwoSq)
  change d∣q/2 at hhalfd
  rw [hhalf] at hhalfd
  have hxhalf : x∣H*(2*w+1) := (hxy ▸ dvd_mul_right x y).trans hhalfd
  have hxodd : x.Coprime (2*w+1) := hb ▸ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣2*w+1)).pow_left b
  have hshort : d∣H*c^j := hxy ▸ Nat.mul_dvd_mul (hxodd.dvd_of_dvd_mul_right hxhalf) hy
  have hqn : ¬q∣s^j := fun hh => hsnz ((ZMod.natCast_eq_zero_iff _ _).mpr (hq.dvd_of_dvd_pow hh))
  have hres := HaslerPartial.prime_power_dvd_mersenne_order (pow_pos hs _) hq hi hqn (hqs.trans hper)
  obtain ⟨z,hz⟩ := hshort
  change q^i∣2^(H*c^j)-1
  rw [hz,pow_mul]
  exact hres.trans (Nat.sub_one_dvd_pow_sub_one _ _)

/-- This test allows arbitrary squarefree kernel and arbitrary exponents.
A different missing prime may be needed at each prime-power factor. -/
theorem residue {s f j : ℕ} (hs : 0<s) (hs2 : 2∣s) (hf : 2≤f)
    (hper : s^(2^f)+1 ∣ 2^(s^j)-1) :
    (s^(2^f)+1).gcd ((kernelPrimes s).lcm (layer s (2^f) j)) ≡ 1 [MOD 4*2^f] := by
  let H := (2:ℕ)^f
  let N := s^H+1
  let M := (kernelPrimes s).lcm (layer s H j)
  let G := N.gcd M
  have hN : N≠0 := by dsimp [N]; omega
  have hff (t:ℕ) (ht:2≤t) : t+2 ≤ (2:ℕ)^t := by
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ]; omega
  have hNpow : 4*H ∣ s^H := by
    have h4 : 4*H=2^(f+2) := by dsimp [H]; rw [pow_add]; ring
    rw [h4]
    exact (pow_dvd_pow 2 (hff f hf)).trans (pow_dvd_pow_of_dvd hs2 H)
  have hNres : N ≡ 1 [MOD 4*H] :=
    (Nat.modEq_zero_iff_dvd.mpr hNpow).add_right 1
  obtain ⟨c,hc⟩ : G∣N := Nat.gcd_dvd_left _ _
  have hc0 : c≠0 := fun hz => hN (by simp [hc,hz])
  have hcert (q:ℕ) (hq:q.Prime) (hqc:q∣c) : q ≡ 1 [MOD 4*H] := by
    let : Fact q.Prime := ⟨hq⟩
    have hqN : q∣N := hc ▸ hqc.trans (dvd_mul_left _ _)
    have hq2 : q≠2 := by
      rintro rfl
      have h2pow := hs2.trans (dvd_pow_self s (by dsimp [H]; positivity : H≠0))
      change 2∣s^H+1 at hqN
      omega
    have htwo : (2:ZMod q) ≠ 0 := by
      intro hz
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqN
    dsimp [N] at hz; push_cast at hz
    have hSH : (s:ZMod q)^H = -1 := eq_neg_of_add_eq_zero_left hz
    have hS2H : (s:ZMod q)^(2^(f+1))=1 := by rw [pow_succ,pow_mul]; change ((s:ZMod q)^H)^2=1; rw [hSH]; norm_num
    have hn : (s:ZMod q)^H≠1 := by rw [hSH]; exact fun h => htwo (by linear_combination -h)
    have hord : orderOf (s:ZMod q) = 2^(f+1) := orderOf_eq_prime_pow (p:=2) (n:=f) hn hS2H
    have hsnz : (s:ZMod q)≠0 := by intro hh; rw [hh,zero_pow (by positivity : (2:ℕ)^(f+1)≠0)] at hS2H; exact zero_ne_one hS2H
    have ht := ZMod.orderOf_dvd_card_sub_one hsnz
    rw [hord,pow_succ'] at ht
    obtain ⟨z,hz⟩ : (2*H)∣q-1 := ht
    by_cases he : Even z
    · obtain ⟨w,hw⟩ := he
      apply (Nat.modEq_of_dvd' hq.pos _).symm
      exact ⟨w,by rw [hz,hw]; ring⟩
    obtain ⟨w,hw⟩ := Nat.not_even_iff_odd.mp he
    have hqform : q-1=2*2^f*(2*w+1) := by rw [hz,hw]
    let i := N.factorization q
    have hi := hq.factorization_pos_of_dvd hN hqN
    have hqpow : q^i∣N := (hq.pow_dvd_iff_le_factorization hN).mpr le_rfl
    obtain ⟨p,hp,_,_,hM⟩ := omitted hs hf hq hi hqform hqpow hper
    have hG : q^i∣G := Nat.dvd_gcd hqpow (hM.trans (Finset.dvd_lcm hp))
    have hbad := Nat.mul_dvd_mul hG hqc
    rw [←pow_succ,←hc] at hbad
    exact (Nat.pow_succ_factorization_not_dvd hN hq hbad).elim
  have hcres := modEq_one_of_prime_divisors hc0 hcert
  have he := hNres
  rw [hc] at he
  exact (by simpa using (hcres.mul_left G).symm : G ≡ G*c [MOD 4*H]).trans he


#print axioms residue
#print axioms omitted
end HaslerSquarefreeKernel