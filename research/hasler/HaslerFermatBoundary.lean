import HaslerFermatOrderLayer

namespace HaslerFermatBoundary

open private order_test from HaslerOrderInterface

/-- If the quotient (C−1)/D is odd and C≤k+1, any successful
quadratic-successor test must contain a genuinely odd local order factor. -/
theorem forced_odd {k t C z : ℕ} (hk : 1 < k) (hz : Odd z)
    (hC : 2^(2^t)-1 = (k-1)*C) (hCZ : C = 2^t*z+1) (hsmall : C ≤ k+1)
    (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ orderOf (2 : ZMod (k^2+1)) := by
  let d := orderOf (2 : ZMod (k^2+1))
  let D : ℕ := 2^t
  have hD : 0 < D := by dsimp [D]; positivity
  have hpow : 1 < (2:ℕ)^D := one_lt_pow₀ (by decide) hD.ne'
  change 2^D-1 = (k-1)*C at hC
  have hkle : k ≤ 2^D := by
    have hd : k-1 ∣ 2^D-1 := ⟨C,hC⟩
    have := Nat.le_of_dvd (by omega : 0 < 2^D-1) hd
    omega
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hs (by omega)
  by_contra! hn
  have he := Nat.eq_prime_pow_of_unique_prime_dvd hdpos.ne' (p := 2) (by
    intro p hp hpd; by_contra hne; exact hn p hp hne hpd)
  let a := d.primeFactorsList.length
  change d = 2^a at he
  have hdle := Nat.le_of_dvd (by omega : 0 < k) hs
  have hs' : 2^a ∣ k := he ▸ hs
  have ha : a ≤ D := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (show (2:ℕ)^a ≤ 2^D from he ▸ hdle.trans hkle)
  have hbase : 2^a ∣ (2:ℕ)^D := pow_dvd_pow _ ha
  have hkc : k*C = 2^D+(C-1) := by
    calc
      k*C = (k-1)*C+C := by
        conv_lhs => arg 1; rw [← Nat.sub_add_cancel hk.le]
        ring
      _ = 2^D+(C-1) := by omega
  have hdsub := Nat.dvd_sub (hs'.trans (dvd_mul_right k C)) hbase
  rw [hkc,Nat.add_sub_cancel_left] at hdsub
  rw [hCZ,Nat.add_sub_cancel] at hdsub
  have hdD : 2^a ∣ D := ((Nat.prime_two.coprime_iff_not_dvd.mpr hz.not_two_dvd_nat).pow_left a).dvd_mul_right.mp hdsub
  have hbig := (order_test (k^2+1) D).mp (he ▸ hdD)
  have hle := Nat.le_of_dvd (by omega : 0 < 2^D-1) hbig
  have hm := Nat.mul_le_mul_left (k-1) hsmall
  have hsq : (k-1)*(k+1)+1 = k^2 := by
    have hpred := Nat.sub_add_cancel hk.le
    generalize k-1 = y at *; rw [← hpred]; ring
  omega

private theorem fermat_order {t : ℕ} (ht : 0 < t) : orderOf (2 : ZMod (2^t+1)) = 2*t := by
  let d := orderOf (2 : ZMod (2^t+1))
  have h2t : d ∣ 2*t := (order_test _ _).mpr (by
    refine ⟨2^t-1,?_⟩
    rw [mul_comm 2 t,pow_mul]
    apply Nat.sub_eq_of_eq_add
    have he := Nat.sub_add_cancel (Nat.one_le_pow t 2 (by decide))
    generalize (2:ℕ)^t = x at *; generalize x-1 = y at *; rw [← he]; ring)
  have hdpos := Nat.pos_of_dvd_of_pos h2t (by omega : 0 < 2*t)
  have hdlo : t < d := by
    by_contra! hh
    have hM := (order_test (2^t+1) d).mp (dvd_refl d)
    have hh2 := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hdpos.ne'
    have hle := Nat.le_of_dvd (by omega : 0 < 2^d-1) hM
    have hmono := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
    omega
  obtain ⟨b,hb⟩ := h2t
  rcases b with _|_|q
  · rw [mul_zero] at hb; omega
  · change 2*t = d*1 at hb; simpa only [mul_one] using hb.symm
  · have hh := Nat.mul_le_mul_left d (show 2 ≤ q+2 by omega)
    change 2*t = d*(q+2) at hb
    omega

/-- For the smallest nontrivial H2 complement D+1, the order exponent
t is itself dyadic and a successful quadratic test needs an odd prime
strictly larger than 12t, of the precise order layer described above. -/
theorem smallest_complement {k t : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (hC : 2^(2^t)-1 = (k-1)*(2^t+1)) (hdk : 2^t ∣ k)
    (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) :
    ∃ u p w : ℕ, t = 2^u ∧ p.Prime ∧ p ≠ 2 ∧ p ∣ orderOf (2 : ZMod (k^2+1)) ∧
      3 ≤ w ∧ w ∣ 2^(t-u)-1 ∧ orderOf (2 : ZMod p) = 2*t*w ∧
      4*t*w ∣ p-1 ∧ 12*t < p := by
  have hF : 2^t+1 ∣ 2^(2^t)-1 := hC ▸ dvd_mul_left _ _
  have hf := (order_test _ _).mpr hF
  rw [fermat_order (by omega : 0 < t)] at hf
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_mul_left t 2).trans hf)
  have hu2 : 2 ≤ u := by
    by_contra! hh
    have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : u ≤ 1)
    omega
  have hn : 0 < t-u := by rw [hu]; have h := Nat.lt_two_pow_self (n := u); omega
  have hgap : 2^u*2^(t-u) = (2:ℕ)^t := by rw [← pow_add]; congr 1; omega
  obtain ⟨p,hp,hp2,hpd⟩ := forced_odd hk (show Odd 1 by decide) hC (by simp)
    (Nat.add_le_add_right (Nat.le_of_dvd (by omega : 0 < k) hdk) 1) hs
  have hC' : 2^(2^u*2^(t-u))-1 = (k-1)*(2^(2^u)+1) := by rwa [hgap,← hu]
  obtain ⟨w,hw,hwh,hord,hp1,hpg⟩ := HaslerFermatOrderLayer.successor_prime_gap hk hu2 hn hC'
    (hgap ▸ hdk) hs hp hp2 hpd
  refine ⟨u,p,w,hu,hp,hp2,hpd,hw,hwh,?_,?_,hu ▸ hpg⟩
  · rw [hord, hu,pow_succ]; ring
  · rwa [show 4*t*w = 2^(u+2)*w by rw [hu,pow_add]; ring]

end HaslerFermatBoundary
#print axioms HaslerFermatBoundary.forced_odd
#print axioms HaslerFermatBoundary.smallest_complement
