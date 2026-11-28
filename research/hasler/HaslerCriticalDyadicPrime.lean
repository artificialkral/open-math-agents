import HaslerEvenValuationFive

namespace HaslerCriticalDyadicPrime
open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- At an even base with a single odd prime, the entire multiplicity of
each prime of exact dyadic valuation f+1 in q-1 must fit in 2^(2^f)-1.
The size of the two prime exponents of s and the power period are free. -/
theorem critical_power {s p q a e f i j w : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hs : s=2^a*p^e) (hf : 2≤f) (hq : q.Prime) (hi : 0 < i)
    (hqform : q-1=2*2^f*(2*w+1)) (hqs : q^i ∣ s^(2^f)+1)
    (hper : s^(2^f)+1 ∣ 2^(s^j)-1) : q^i ∣ 2^(2^f)-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  let H := (2:ℕ)^f
  let d := orderOf (2:ZMod q)
  have hH : 4∣H := pow_dvd_pow 2 hf
  have hQ : q=2*H*(2*w+1)+1 := by change q-1=2*H*(2*w+1) at hqform; have := hq.pos; omega
  obtain ⟨u,hu⟩ := hH
  have hq8 : q % 8=1 := by
    rw [hQ,hu,show 2*(4*u)*(2*w+1)=8*(u*(2*w+1)) by ring]
    omega
  have hq2 : q≠2 := by omega
  have htwo : (2:ZMod q) ≠ 0 := by
    intro hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hqdiv := (dvd_pow_self q hi.ne').trans hqs
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqdiv
  push_cast at hz
  have hsH : (s:ZMod q)^H = -1 := eq_neg_of_add_eq_zero_left hz
  have hhalf : q/2=H*(2*w+1) := by rw [hQ,show 2*H*(2*w+1)=2*(H*(2*w+1)) by ring]; omega
  have hneg : (-1:ZMod q)≠1 := fun hh => htwo (by linear_combination -hh)
  have hsnz : (s:ZMod q)≠0 := by
    intro hh
    rw [hh,zero_pow (by dsimp [H]; positivity : H≠0)] at hsH
    exact one_ne_zero (by linear_combination hsH : (1:ZMod q)=0)
  have hns : ¬IsSquare (s:ZMod q) := by
    intro hh
    have he := (ZMod.euler_criterion q hsnz).mp hh
    rw [hhalf,pow_mul,hsH,(show Odd (2*w+1) from ⟨w,rfl⟩).neg_one_pow] at he
    exact hneg he
  have htwoSq := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
  have hdq : d∣q-1 := ZMod.orderOf_dvd_card_sub_one htwo
  have hnod : ¬p∣d := by
    intro hp0
    have he : (q:ZMod p)=1 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff q 1 p).mpr (Nat.modEq_of_dvd' hq.pos (hp0.trans hdq)).symm
    have hps : IsSquare (p:ZMod q) := by
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=q) (q:=p) (by omega) hp2).mpr
      rw [he]; exact IsSquare.one
    apply hns
    rw [hs]; push_cast
    exact (htwoSq.pow a).mul (hps.pow e)
  have hd : d∣s^j := (order_test q _).mpr (hqdiv.trans hper)
  have hc := (hp.coprime_iff_not_dvd.mpr hnod).symm.pow_right (e*j)
  have hd2 : d∣2^(a*j) := by
    apply hc.dvd_of_dvd_mul_right
    simpa only [hs,mul_pow,←pow_mul] using hd
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
  have hhalfdiv := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion q htwo).mp htwoSq)
  change d∣q/2 at hhalfdiv
  rw [hhalf] at hhalfdiv
  have hc2 : (2:ℕ).Coprime (2*w+1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop : d.Coprime (2*w+1) := by rw [hb]; exact hc2.pow_left b
  have hdH : d∣H := hcop.dvd_of_dvd_mul_right hhalfdiv
  have hqn : ¬q∣s^j := by
    intro hh
    have hqS := hq.dvd_of_dvd_pow hh
    exact hsnz ((ZMod.natCast_eq_zero_iff s q).mpr hqS)
  have hpos : 0<s^j := by rw [hs]; exact pow_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _)) _
  have hres := HaslerPartial.prime_power_dvd_mersenne_order hpos hq hi hqn (hqs.trans hper)
  obtain ⟨z,hz⟩ := hdH
  change q^i∣2^H-1
  rw [hz,pow_mul]
  exact hres.trans (Nat.sub_one_dvd_pow_sub_one _ _)

/-- The first nontrivial singleton in the critical layer is 17. Its square
cannot fit in 255, and the remaining quotient must be one modulo 32. -/
theorem seventeen {s p a e : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (ha : 0<a) (hs : s=2^a*p^e) (h17 : 17∣s^8+1) (j : ℕ) :
    ¬s^8+1 ∣ 2^(s^j)-1 := by
  intro hper
  have hs2 : 2∣s := hs ▸ (dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _)
  have hs32 : 32∣s^8 := (by decide : 32∣2^8).trans (pow_dvd_pow_of_dvd hs2 8)
  have hnoc : ¬17^2∣s^8+1 := by
    intro hh
    have := critical_power (f:=3) (q:=17) (w:=0) hp hp2 hs (by decide) (by decide)
      (by decide : 0<2) (by decide) hh hper
    exact (by decide : ¬17^2∣255) this
  obtain ⟨t,ht⟩ := h17
  have ht0 : t≠0 := by omega
  have ht17 : ¬17∣t := by
    intro hh
    exact hnoc (ht ▸ Nat.mul_dvd_mul_left 17 hh)
  have hpr (q:ℕ) (hq:q.Prime) (hqt:q∣t) : q ≡ 1 [MOD 32] := by
    let : Fact q.Prime := ⟨hq⟩
    have hqs := hqt.trans (ht ▸ dvd_mul_left t 17)
    have hq2 : q≠2 := by
      rintro rfl
      have hh := (by decide : 2∣32).trans hs32
      omega
    have htwo : (2:ZMod q) ≠ 0 := by
      intro hz
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqs
    push_cast at hz
    have h8 : (s:ZMod q)^8 = -1 := eq_neg_of_add_eq_zero_left hz
    have h16 : (s:ZMod q)^16 = 1 := by rw [show (16:ℕ)=8*2 by decide,pow_mul,h8]; norm_num
    have hd : orderOf (s:ZMod q) = 16 := orderOf_eq_prime_pow (p:=2) (n:=3)
      (by change (s:ZMod q)^8≠1; rw [h8]; intro he; exact htwo (by linear_combination -he)) h16
    have hsnz : (s:ZMod q) ≠ 0 := by
      intro he; rw [he,zero_pow (by decide : 16≠0)] at h16; exact zero_ne_one h16
    have hold := ZMod.orderOf_dvd_card_sub_one hsnz
    rw [hd] at hold
    change q%32=1%32
    by_contra hn
    have hQ : q-1 = 2*2^3*(2*(q/32)+1) := by have := hq.pos; omega
    have hm : q∣255 := by
      have hh := critical_power (f:=3) (w:=q/32) hp hp2 hs (by decide) hq (i:=1) (by decide) hQ (by simpa using hqs) hper
      simpa using hh
    rcases hq.dvd_mul.mp (show q∣15*17 from hm) with hd15|hd17
    · have hl := Nat.le_of_dvd (by decide : 0<15) hd15
      omega
    · exact ht17 (((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 17)).mp hd17) ▸ hqt)
  have ht32 := modEq_one_of_prime_divisors ht0 hpr
  change t%32=1%32 at ht32
  omega

/-- If p^8 = -1 modulo 17, every fourth power of every base
2^a*p^(2b+1) is excluded, without an upper bound on any index. -/
theorem exclude {p a b j : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : 0<a)
    (hp17 : (p:ZMod 17)^8 = -1) :
    ¬((2^a*p^(2*b+1))^(4*j))^4-1 ∣ 2^((2^a*p^(2*b+1))^(4*j))-1 := by
  let s := 2^a*p^(2*b+1)
  have hpos : 1≤s := Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _)
  have h17 : 17∣s^8+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [s]; push_cast
    have hf : ((2:ZMod 17)^a)^8=1 := by
      rw [←pow_mul,Nat.mul_comm a 8,pow_mul,show (2:ZMod 17)^8=1 by decide,one_pow]
    rw [mul_pow,hf,one_mul,←pow_mul,Nat.mul_comm (2*b+1) 8,pow_mul,hp17,
      (show Odd (2*b+1) from ⟨b,rfl⟩).neg_one_pow,neg_add_cancel]
  intro full
  apply seventeen hp hp2 ha (s:=s) rfl h17 (4*j)
  apply dvd_trans _ full
  have hfac : s^8+1 ∣ s^16-1 := by
    refine ⟨s^8-1,Nat.sub_eq_of_eq_add ?_⟩
    have hz := Nat.sub_add_cancel (Nat.one_le_pow 8 s hpos)
    rw [show s^16=(s^8)^2 by ring]
    generalize s^8-1=y at hz ⊢
    rw [←hz]; ring
  apply hfac.trans
  rw [show (s^(4*j))^4=(s^16)^j by ring]
  exact Nat.sub_one_dvd_pow_sub_one _ _

#print axioms critical_power
#print axioms seventeen
#print axioms exclude
end HaslerCriticalDyadicPrime