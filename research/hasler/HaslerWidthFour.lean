import HaslerQuadraticGap

namespace HaslerWidthFour

/-- An odd power that is one modulo a power of two already has base one
modulo that same power of two. -/
private theorem odd_power_ancestry {p e v : ℕ} (hv : 0 < v) (he : Odd e)
    (hm : p^e ≡ 1 [MOD 2^v]) : p ≡ 1 [MOD 2^v] := by
  have h2x : 2 ∣ 2^v := dvd_pow_self 2 hv.ne'
  have hepos : 0 < e := by obtain ⟨c,hc⟩ := he; omega
  have hpodd : ¬ 2 ∣ p := by
    intro hp
    have hx := (hp.trans (dvd_pow_self p hepos.ne'))
    have hpow := hm.of_dvd h2x
    exact (by decide : ¬2 ∣ 1) ((Nat.modEq_zero_iff_dvd.mp
      (hpow.symm.trans (Nat.modEq_zero_iff_dvd.mpr hx))))
  have ht := Nat.ModEq.pow_totient ((Nat.prime_two.coprime_iff_not_dvd.mpr hpodd).symm.pow_right v)
  rw [Nat.totient_prime_pow Nat.prime_two hv] at ht
  simp only [Nat.reduceSub,mul_one] at ht
  let z := (p : ZMod (2^v))
  have hz : z^e=1 := by simpa [z] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  have hzt : z^(2^(v-1))=1 := by simpa [z] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  have hde := orderOf_dvd_of_pow_eq_one hz
  have hdt := orderOf_dvd_of_pow_eq_one hzt
  have hcop : (2^(v-1)).Coprime e :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨n,hn⟩ := he; omega)).pow_left _
  have hone := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdt hde)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa [z] using orderOf_eq_one_iff.mp hone

/-- At width four the odd cofactor is never a nontrivial perfect power,
even if its proposed base is composite. -/
theorem no_proper_power {v p e : ℕ} (hv : 0 < v) (hp : 1 < p) (he : 0 < e)
    (h : (2^v)^2-2^v+1=p^e) : e=1 := by
  let x := (2:ℕ)^v
  have hx : 1 < x := one_lt_pow₀ (by decide) hv.ne'
  change x^2-x+1=p^e at h
  have hxl : x ≤ x^2 := by nlinarith
  have hsub := Nat.sub_add_cancel hxl
  have hx1 := Nat.sub_add_cancel hx.le
  have hmul : p^e=x*(x-1)+1 := by nlinarith only [h,hsub,hx1,congrArg (fun t:ℕ => x*t) hx1]
  rcases Nat.even_or_odd e with hev|hod
  · obtain ⟨a,ha⟩ := hev
    let w := p^a
    have hsq : p^e=w^2 := by rw [ha,pow_add]; dsimp [w]; ring
    have hsmall : w<x := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      nlinarith only [this,hsq,h,hsub,hx]
    have := Nat.pow_le_pow_left (show w≤x-1 by omega) 2
    nlinarith only [this,hsq,h,hsub,hx1,congrArg (fun t:ℕ => t*t) hx1,hx]
  · have hm : p^e ≡ 1 [MOD x] := by rw [hmul]; simp [Nat.ModEq]
    have hbase := odd_power_ancestry hv hod hm
    have hpge : x ≤ p-1 := Nat.le_of_dvd (by omega)
      ((Nat.modEq_iff_dvd' hp.le).mp hbase.symm)
    by_contra hn
    have hlt : x^2 < p^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hle : p^2 ≤ p^e := Nat.pow_le_pow_right hp.le (by omega)
    omega

#print axioms no_proper_power
end HaslerWidthFour