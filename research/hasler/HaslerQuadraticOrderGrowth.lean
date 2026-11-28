import HaslerDyadicRootWindow

namespace HaslerQuadraticOrderGrowth
open private order_test from HaslerOrderInterface

/-- A fourth root at the prime quadratic successor gives a lower bound
on the reduced period involving both factors of k. -/
theorem period_bound {k a m h : ℕ} (hk : k=2^a*m) (hm : 1<m) (ho : Odd m)
    (hq : (k^2+1).Prime) (hh : 0<h) (hp : k^2+1∣2^(4*h)-1) :
    2^(3*a)*(m*(m-1)) < 2^h := by
  have hD : 0<(2:ℕ)^a := pow_pos (by decide) _
  have hk1 : 1<k := hk ▸ hm.trans_le (Nat.le_mul_of_pos_left _ hD)
  have hn : ¬ ∃ j : ℕ, k=2^j := by
    rintro ⟨j,hj⟩
    obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show m∣2^j from hj ▸ hk ▸ dvd_mul_left _ _)
    rcases Nat.eq_zero_or_pos v with rfl|hv0
    · simp [hv] at hm
    · exact ho.not_two_dvd_nat (hv ▸ dvd_pow_self 2 hv0.ne')
  have hw := HaslerDyadicRootWindow.dyadic_gap hk1 (by decide : 2≤2) hq hn
    (hk ▸ dvd_mul_right (2^a) m) hh hp
  simp only [Nat.reduceSub,pow_one] at hw
  rw [hk] at hw
  rw [Nat.mul_comm 3 a,pow_mul]
  have hm' : m-1+1=m := Nat.sub_add_cancel hm.le
  let D := (2:ℕ)^a
  change D*( (D*m)^2+1) ≤ 2^h+D*m at hw
  change D^3*(m*(m-1)) < 2^h
  have hDDD : D ≤ D^3 := by
    simpa using (Nat.pow_le_pow_right (n:=D) hD (show 1≤3 by decide))
  have hpos : 0<D := hD
  have hstep : D^3*(m*(m-1))+D*m < D*((D*m)^2+1) := calc
    _ ≤ D^3*(m*(m-1))+D^3*m := Nat.add_le_add_left (Nat.mul_le_mul_right m hDDD) _
    _ = D^3*(m*(m-1+1)) := by ring
    _ = D^3*(m*m) := by rw [hm']
    _ < D^3*(m*m)+D := by omega
    _ = _ := by ring
  exact Nat.lt_of_add_lt_add_right (hstep.trans_le hw)

/-- If the odd part is at most three times the dyadic exponent, any
passing prime quadratic successor must have order divisible by eight. -/
theorem eight_dvd {k a m : ℕ} (hk : k=2^a*m) (hm : 1<m) (ho : Odd m)
    (hq : (k^2+1).Prime) (hsmall : m≤3*a)
    (hp : orderOf (2:ZMod (k^2+1))∣k) : 8∣orderOf (2:ZMod (k^2+1)) := by
  by_contra h
  let d := orderOf (2:ZMod (k^2+1))
  change ¬8∣d at h
  obtain ⟨A,B,hA,hB,hd⟩ := dvd_mul.mp (show d∣2^a*m from hk ▸ hp)
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hA
  have hh : i≤2 := by
    by_contra! hi'
    apply h
    rw [hd,hi]
    exact (show 8∣2^i from pow_dvd_pow 2 (by omega : 3 ≤ i)).trans (dvd_mul_right _ _)
  have hfour : d∣4*m := by
    rw [hd,hi]
    exact Nat.mul_dvd_mul (show 2^i∣4 from pow_dvd_pow 2 hh) hB
  have H := period_bound hk hm ho hq (by omega : 0<m) ((order_test _ _).mp hfour)
  have hmpos : 0<m*(m-1) := Nat.mul_pos (by omega) (by omega)
  have hl := Nat.le_mul_of_pos_right (2^(3*a)) hmpos
  have hh' := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hsmall
  omega

end HaslerQuadraticOrderGrowth
#print axioms HaslerQuadraticOrderGrowth.period_bound
#print axioms HaslerQuadraticOrderGrowth.eight_dvd
