import HaslerFermatComplementCount

namespace HaslerPrimeComplementStructure
open HaslerFivePartial (layer remainder)
open HaslerFermatWitnesses (surplus)
open private strict_size from HaslerReciprocalPair
open private all_factors from HaslerFermatWitnesses

private theorem disjoint {t : ℕ} (ht : 14≤t) (hu : t≤16) :
    (remainder t).Coprime (surplus (t-1)) := by
  let X := (2:ℕ)^(2^(t-1))
  have ha : remainder t∣X+1 := by
    change remainder t∣layer t
    exact (HaslerFivePartial.data (by omega : 13≤t) hu).1 ▸ dvd_mul_left _ _
  have hb : surplus (t-1)∣X-1 := all_factors (by omega : 13≤t-1) (by omega : t-1≤16) ▸ dvd_mul_left _ _
  have he : 2∣X := dvd_pow_self 2 (pow_ne_zero _ (by decide : (2:ℕ)≠0))
  have hX : 0<X := by dsimp [X]; positivity
  by_contra hn
  obtain ⟨q,hq,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hP := h1.trans ha
  have hM := h2.trans hb
  have hd : q∣2 := (Nat.dvd_add_iff_right hM).mpr (by convert hP using 1; omega)
  have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
  subst q
  omega

/-- With a prime complementary factor the three separate witnesses
produce four pairwise different primes, two in the current residual
factor and two in the product from strictly earlier layers. -/
theorem four_from {t B C k : ℕ} (ht : 13≤t) (hu : t≤16) (hB : 1<B)
    (hf : B*C=layer t) (hk : k=65535*B+1) (hc : C.Prime)
    (ha : k^4-1∣2^k-1) (hi : k^4-1∣2^(2^t)-1)
    (hh : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p∣B ∧ q∣k+1 ∧ r∣k^2+1 ∧ p∣remainder t ∧ p*q*r∣surplus t) :
    14≤t ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      ({p,C,q,r}:Finset ℕ).card=4 ∧ p∣B ∧ q∣k+1 ∧ r∣k^2+1 ∧
      p*C∣remainder t ∧ q*r∣surplus (t-1) := by
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,hpB,hqk,hrk,hpU,hpqr⟩ := hh
  have hqd := ((dvd_mul_left q p).trans (dvd_mul_right _ r)).trans hpqr
  have hrd := (dvd_mul_left r (p*q)).trans hpqr
  have hqU := HaslerFermatComplementCount.earlier ht hu hB hf hk hc ha hi hq
    (hqk.trans (dvd_mul_right _ _)) hqd
  have hrU := HaslerFermatComplementCount.earlier ht hu hB hf hk hc ha hi hr
    (hrk.trans (dvd_mul_left _ _)) hrd
  have ht14 : 14≤t := by
    by_contra! hn
    have heq : t=13 := by omega
    subst t
    exact hq.not_dvd_one hqU
  have hdis := disjoint ht14 hu
  obtain ⟨_,j,_,hj,_,hjC,_,hjU,_,_,_⟩ := HaslerFivePartial.unknown_split ht hu hB hf (hk ▸ ha)
  have hCU : C∣remainder t := (Nat.prime_dvd_prime_iff_eq hj hc).mp hjC ▸ hjU
  have hCq : C≠q := fun h => hc.not_dvd_one (hdis.gcd_eq_one ▸ Nat.dvd_gcd hCU (h ▸ hqU))
  have hCr : C≠r := fun h => hc.not_dvd_one (hdis.gcd_eq_one ▸ Nat.dvd_gcd hCU (h ▸ hrU))
  let X := (2:ℕ)^(2^(t-1))
  have hx : (2:ℕ)^(2^t)=X^2 := by
    dsimp [X]
    conv_lhs => rw [show t=t-1+1 by omega,pow_succ 2 (t-1),pow_mul]
  have hs := strict_size (pow_pos (by decide) (t-1)) hB (show B*C=X+1 from hf) hk (hx ▸ hi)
  change k^2<X at hs
  have hlt : B<C := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left B h
    have h2 := Nat.pow_le_pow_left (show B≤k by omega) 2
    have h3 : B*C=X+1 := hf
    nlinarith only [h1,h2,h3,hs]
  have hpC : p≠C := by have := Nat.le_of_dvd (show 0<B by omega) hpB; omega
  refine ⟨ht14,p,q,r,hp,hq,hr,?_,hpB,hqk,hrk,
    ((Nat.coprime_primes hp hc).mpr hpC).mul_dvd_of_dvd_of_dvd hpU hCU,
    ((Nat.coprime_primes hq hr).mpr hqr).mul_dvd_of_dvd_of_dvd hqU hrU⟩
  simp [hpC,hpq,hpr,hCq,hCr,hqr]

end HaslerPrimeComplementStructure

#print axioms HaslerPrimeComplementStructure.four_from