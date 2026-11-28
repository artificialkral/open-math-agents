import HaslerPowerResidue
import Batteries.Tactic.OpenPrivate

namespace HaslerPowerOrderBound
open private order_test from HaslerOrderInterface

private theorem parity {k a m p e : ℕ} (hp : p.Prime) (he : 0<e) (hs : k=2^a*m^(p^e))
    (hc : (4*a).Coprime (p^e)) : 2∣k ∧ p≠2 := by
  have ha : 0<a := by
    by_contra! hz
    have : a=0 := by omega
    rw [this,mul_zero,Nat.coprime_zero_left] at hc
    exact (one_lt_pow₀ hp.one_lt he.ne').ne' hc
  refine ⟨hs ▸ (dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _),?_⟩
  rintro rfl
  have hd := Nat.dvd_gcd (show 2∣4*a from (by decide : 2∣4).trans (dvd_mul_right _ _)) (dvd_pow_self 2 he.ne')
  exact Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ hd)

private theorem coprime_two_pow {p t : ℕ} (hp : p.Prime) (hn : p≠2) : (2:ℕ).Coprime (p^t) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h ↦ hn ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).pow_right t

/-- The amplified local prime and its complementary predecessor factor.
Oddness of both factors contributes a further factor of two on each side. -/
theorem predecessor_factors {k a m p e s : ℕ} (hk : 1<k) (hp : p.Prime) (he : 0<e) (hs : 0<s)
    (hshape : k=2^a*m^(p^e)) (hc : (4*a).Coprime (p^e))
    (hord : p^s∣orderOf (2:ZMod (k-1))) (hper : orderOf (2:ZMod (k-1))∣k) :
    ∃ q r : ℕ, q.Prime ∧ k=q*r+1 ∧ p^s∣orderOf (2:ZMod q) ∧
      2*p^(s+e)∣q-1 ∧ 2*p^s∣r+1 := by
  have hkcop : (k-1).Coprime k := by
    conv_rhs => rw [←Nat.sub_add_cancel hk.le]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨q,hq,hqd,hqo⟩ := HaslerPartial.prime_order_witness (by omega : 0<k) hkcop
    ((order_test _ _).mp hper) hp hs hord
  have hqs := HaslerPowerResidue.quartic_amplification hk hp he hs hshape hc hq
    (hqd.trans (Nat.sub_one_dvd_pow_sub_one k 4)) hqo
  obtain ⟨r,hr⟩ := hqd
  have hk' : k=q*r+1 := by omega
  obtain ⟨hk2,hp2⟩ := parity hp he hshape hc
  have hodd : ¬2∣q*r := by omega
  have hq2 : ¬2∣q := fun h ↦ hodd (h.trans (dvd_mul_right _ _))
  have hr2 : ¬2∣r := fun h ↦ hodd (h.trans (dvd_mul_left _ _))
  have hqm : 1≡q [MOD p^s] := Nat.modEq_of_dvd' hq.one_lt.le ((pow_dvd_pow p (by omega : s≤s+e)).trans hqs)
  have hm := (hqm.mul_right r).add_right 1
  rw [one_mul,←hk'] at hm
  have hrd := Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr (hord.trans hper)))
  exact ⟨q,r,hq,hk',hqo,(coprime_two_pow hp hp2).mul_dvd_of_dvd_of_dvd (by omega) hqs,
    (coprime_two_pow hp hp2).mul_dvd_of_dvd_of_dvd (by omega) hrd⟩

/-- Quantitative bound with parity on both factors, and the square
bound when the amplified prime power also divides k. -/
theorem bounds {k a m p e s : ℕ} (hk : 1<k) (hp : p.Prime) (he : 0<e) (hs : 0<s)
    (hshape : k=2^a*m^(p^e)) (hc : (4*a).Coprime (p^e))
    (hord : p^s∣orderOf (2:ZMod (k-1))) (hper : orderOf (2:ZMod (k-1))∣k) :
    1+(2*p^(s+e)+1)*(2*p^s-1)≤k ∧ (p^(s+e)∣k → 4*p^(2*(s+e))≤k) := by
  obtain ⟨q,r,hq,hkr,_,hQ,hR⟩ := predecessor_factors hk hp he hs hshape hc hord hper
  have hqpos := hq.one_lt
  have hqle := Nat.le_of_dvd (by omega : 0<q-1) hQ
  have hrle := Nat.le_of_dvd (Nat.succ_pos r) hR
  constructor
  · have hb := Nat.mul_le_mul (by omega : 2*p^(s+e)+1≤q) (by omega : 2*p^s-1≤r)
    omega
  · intro hpk
    obtain ⟨hk2,hp2⟩ := parity hp he hshape hc
    have hpfull := (coprime_two_pow hp hp2).mul_dvd_of_dvd_of_dvd hk2 hpk
    have hpred : q∣k-1 := ⟨r,by omega⟩
    have h := HaslerPartial.square_le_of_dvd_sub_one hk hqpos hpred hpfull hQ
    rw [mul_pow,←pow_mul,Nat.mul_comm (s+e) 2] at h
    exact h

/-- Because p divides the order and k, it divides m; in particular the
extra divisibility needed for the square bound is automatic in this range. -/
theorem automatic_square {k a m p e s : ℕ} (hk : 1<k) (hp : p.Prime) (he : 0<e) (hs : 0<s)
    (hshape : k=2^a*m^(p^e)) (hc : (4*a).Coprime (p^e))
    (hord : p^s∣orderOf (2:ZMod (k-1))) (hper : orderOf (2:ZMod (k-1))∣k)
    (hsmall : s+e≤p^e) : 4*p^(2*(s+e))≤k := by
  have hpk := (dvd_pow_self p hs.ne').trans (hord.trans hper)
  rw [hshape] at hpk
  obtain htwo | hm := hp.dvd_mul.mp hpk
  · exact ((parity hp he hshape hc).2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow htwo))).elim
  · have hpow := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hm) (p^e)
    exact (bounds hk hp he hs hshape hc hord hper).2 ((pow_dvd_pow p hsmall).trans
      (hpow.trans (hshape ▸ dvd_mul_left _ _)))

theorem bounds_of_hasler {k a m p e s : ℕ} (hk : 1<k) (hp : p.Prime) (he : 0<e) (hs : 0<s)
    (hshape : k=2^a*m^(p^e)) (hc : (4*a).Coprime (p^e))
    (hord : p^s∣orderOf (2:ZMod (k-1))) (hh : k^4-1∣2^k-1) :
    1+(2*p^(s+e)+1)*(2*p^s-1)≤k ∧ (p^(s+e)∣k → 4*p^(2*(s+e))≤k) :=
  bounds hk hp he hs hshape hc hord ((order_test _ _).mpr ((Nat.sub_one_dvd_pow_sub_one k 4).trans hh))

#print axioms predecessor_factors
#print axioms bounds
#print axioms automatic_square
#print axioms bounds_of_hasler
end HaslerPowerOrderBound