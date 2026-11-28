import HaslerOrderInterface
import Mathlib.Data.Int.GCD
import Mathlib.FieldTheory.Finite.Basic

namespace HaslerPowerResidue

/-- An exact positive-exponent identity giving an h-th root of 2
modulo the Hasler quartic, including h = 1. -/
theorem explicit_power {a h m : ℕ} (hc : (4*a).Coprime h) :
    ∃ v<h, ∃ b : ℕ, h*b=1+4*a*v ∧
      (2^b*m^(4*v))^h=2*(2^a*m^h)^(4*v) := by
  have hh : 0<h := by
    by_contra! H
    have hz : h=0 := by omega
    rw [hz,Nat.coprime_zero_right] at hc
    omega
  obtain ⟨v,hv,hm⟩ := Nat.exists_mul_mod_eq_of_coprime (h-1) hc hh.ne'
  have hcong : 4*a*v ≡ h-1 [MOD h] := hm
  have hdiv : h∣1+4*a*v := Nat.modEq_zero_iff_dvd.mp (by
    have H := hcong.add_left 1
    rw [show 1+(h-1)=h by omega] at H
    exact H.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl h)))
  obtain ⟨b,hb⟩ := hdiv
  refine ⟨v,hv,b,hb.symm,?_⟩
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
  rw [mul_comm b h,←hb,show 1+4*a*v=1+a*(4*v) by ring,pow_add,pow_one,
    mul_comm (4*v) h,mul_assoc]

/-- The residue is an h-th power modulo the whole quartic, so it is
also an h-th power modulo every divisor, including prime powers. -/
theorem quartic_root {k a h m : ℕ} (hk : 1<k) (hshape : k=2^a*m^h) (hc : (4*a).Coprime h) :
    ∃ X : ℕ, X^h ≡ 2 [MOD k^4-1] := by
  obtain ⟨v,_,b,_,H⟩ := explicit_power (m:=m) hc
  refine ⟨2^b*m^(4*v),?_⟩
  have hfour : 1 ≡ k^4 [MOD k^4-1] := Nat.modEq_of_dvd' (Nat.one_le_pow 4 k hk.le) dvd_rfl
  have he := (hfour.symm.pow v).mul_left 2
  rw [one_pow,mul_one,←pow_mul] at he
  rwa [H,←hshape]

/-- Removing the gcd of an integer with p^e removes exactly e copies
of p whenever at least one copy of p remains in the quotient. -/
private theorem amplify {p n s e : ℕ} (hp : p.Prime) (hs : 0<s)
    (hd : p^s ∣ n/n.gcd (p^e)) : p^(s+e)∣n := by
  let G := n.gcd (p^e)
  obtain ⟨j,hj,hG⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right n (p^e))
  have hmul : n/G*G=n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hbase : p^s*p^j∣n := by
    rw [←hmul]
    exact mul_dvd_mul hd (by change p^j∣n.gcd (p^e); rw [hG])
  have heq : e=j := by
    by_contra! h
    have hsucc : p^(j+1)∣n := by
      rw [pow_succ,mul_comm]
      exact (mul_dvd_mul (dvd_pow_self p hs.ne') (dvd_refl (p^j))).trans hbase
    have hgd := Nat.dvd_gcd hsucc (pow_dvd_pow p (by omega : j+1≤e))
    rw [hG] at hgd
    have hf := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hgd
    omega
  rwa [heq,pow_add]

/-- If 2 is a p^e-th power modulo an odd prime, a nonzero p-exponent
of its order forces e more copies of p into the prime minus one. -/
theorem local_amplification {p q e s : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : q≠2)
    (hs : 0<s) {x : ZMod q} (hx : x^(p^e)=2)
    (hord : p^s∣orderOf (2:ZMod q)) : p^(s+e)∣q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 : (2:ZMod q)≠0 := by
    intro h
    have hq2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact ho ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
  have hne := pow_ne_zero e hp.ne_zero
  have hx0 : x≠0 := by
    intro h
    rw [h,zero_pow hne] at hx
    exact h2 hx.symm
  rw [←hx,orderOf_pow' _ hne] at hord
  exact (amplify hp hs hord).trans (ZMod.orderOf_dvd_card_sub_one hx0)

/-- The gain in the prime divisor q-1 is unconditional for this shape
of k and uses no Hasler divisibility assumption. -/
theorem quartic_amplification {k a m p e q s : ℕ} (hk : 1<k) (hp : p.Prime)
    (he : 0<e) (hs : 0<s) (hshape : k=2^a*m^(p^e)) (hc : (4*a).Coprime (p^e))
    (hq : q.Prime) (hqd : q∣k^4-1) (hord : p^s∣orderOf (2:ZMod q)) :
    p^(s+e)∣q-1 := by
  have ha : 0<a := by
    by_contra! H
    have h0 : a=0 := by omega
    rw [h0,mul_zero,Nat.coprime_zero_left] at hc
    have := one_lt_pow₀ hp.one_lt he.ne'
    omega
  have hke : 2∣k := hshape ▸ (dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _)
  have hodd : q≠2 := by
    rintro rfl
    have hsq := hke.trans (dvd_pow_self k (by decide : 4≠0))
    have h1 := Nat.dvd_sub hsq hqd
    rw [show k^4-(k^4-1)=1 by have := Nat.one_le_pow 4 k hk.le; omega] at h1
    exact (by decide : ¬2∣1) h1
  obtain ⟨X,hX⟩ := quartic_root hk hshape hc
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hX.of_dvd hqd)
  exact local_amplification hp hq hodd hs (by simpa using h : (X:ZMod q)^(p^e)=2) hord

end HaslerPowerResidue
#print axioms HaslerPowerResidue.explicit_power
#print axioms HaslerPowerResidue.quartic_root
#print axioms HaslerPowerResidue.local_amplification
#print axioms HaslerPowerResidue.quartic_amplification