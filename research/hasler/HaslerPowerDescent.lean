import HaslerPredecessorSquare
import Batteries.Tactic.OpenPrivate

open private pow_two_eq_one_of_dvd from HaslerQuadraticGap

namespace HaslerPowerDescent

/-- A failure to descend from any positive power of s must already be
visible at a prime modulus distinct from s+1. -/
theorem obstruction {s r : ℕ} (hs : 1 < s) (hr : 0 < r)
    (h : (s^r)^4-1 ∣ 2^(s^r)-1) (hn : ¬ s^4-1 ∣ 2^s-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ s^4-1 ∧ q ≠ s+1 ∧
      orderOf (2 : ZMod q) ∣ s^r ∧ ¬orderOf (2 : ZMod q) ∣ s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hfac : s^4-1 ∣ (s^(j+1))^4-1 := by
    rw [← pow_mul, mul_comm (j+1), pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have hbig := hfac.trans h
  let S := ∑ i ∈ Finset.range (s^j), ((2:ℕ)^s)^i
  have hprod : s^4-1 ∣ S*(2^s-1) := by
    dsimp [S]
    rw [geom_sum_mul_of_one_le (Nat.one_le_pow s 2 (by decide)), ← pow_mul, ← pow_succ']
    exact hbig
  have hnc : ¬(s^4-1).Coprime S := fun hc => hn (hc.dvd_mul_left.mp hprod)
  obtain ⟨q,hq,hqd,hqS⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpow := pow_two_eq_one_of_dvd (hqd.trans hbig)
  have hbad : ¬orderOf (2 : ZMod q) ∣ s := by
    intro hlocal
    have hz := orderOf_dvd_iff_pow_eq_one.mp hlocal
    have hqpow : q ∣ s^j := (ZMod.natCast_eq_zero_iff _ _).mp
      (by simpa [S,hz] using (ZMod.natCast_eq_zero_iff S q).mpr hqS)
    have hs4 := (hq.dvd_of_dvd_pow hqpow).trans (dvd_pow_self s (by decide : 4 ≠ 0))
    have hh : q ∣ (s^4-1)+1 := by rwa [Nat.sub_add_cancel (Nat.one_le_pow 4 s hs.le)]
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqd).mpr hh)
  refine ⟨q,hq,hqd,?_,orderOf_dvd_of_pow_eq_one hpow,hbad⟩
  intro he
  let : Fact q.Prime := ⟨hq⟩
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (pow_ne_zero _ (by omega : s ≠ 0))] at hpow
    exact zero_ne_one hpow
  apply hbad
  simpa only [he, Nat.add_sub_cancel] using ZMod.orderOf_dvd_card_sub_one hne

/-- The exceptional prime in the cubic H1 bound cannot account for a
failure of square-root descent. A second prime is required. -/
theorem cubic_exception_second_prime {k p e : ℕ} (hk : 1 < k) (h : k^4-1 ∣ 2^k-1)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) (hpe : p^e ∣ orderOf (2 : ZMod (k-1)))
    (hpk : (p^e)^2 ∣ k) (hsmall : k < (2*p^e)^3) :
    ∃ s : ℕ, k = s^2 ∧ (s+1).Prime ∧ p^e ∣ orderOf (2 : ZMod (s+1)) ∧
      (s^4-1 ∣ 2^s-1 ∨ ∃ q : ℕ, q.Prime ∧ q ∣ s^4-1 ∧ q ≠ s+1 ∧
        orderOf (2 : ZMod q) ∣ s^2 ∧ ¬orderOf (2 : ZMod q) ∣ s) := by
  obtain ⟨w,hw,hwo,hkq⟩ := HaslerPartial.predecessor_square_prime_witness hk h hp hp2 he hpe hpk hsmall
  let s := w-1
  have hw' : s+1 = w := Nat.sub_add_cancel hw.pos
  refine ⟨s,hkq,hw' ▸ hw,hw' ▸ hwo,?_⟩
  by_cases hh : s^4-1 ∣ 2^s-1
  · exact Or.inl hh
  · have hs : 1 < s := by
      by_contra! hle
      have hsq : s^2 ≤ 1^2 := Nat.pow_le_pow_left hle 2
      change k = s^2 at hkq
      omega
    exact Or.inr (obstruction hs (by decide : 0 < 2) (hkq ▸ h) hh)

end HaslerPowerDescent

#print axioms HaslerPowerDescent.obstruction
#print axioms HaslerPowerDescent.cubic_exception_second_prime
