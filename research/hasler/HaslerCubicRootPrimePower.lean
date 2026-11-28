import HaslerCubicPowerShape

namespace HaslerCubicRootPrimePower
open private order_test from HaslerOrderInterface

/-- If the root predecessor is a prime power, the entire power of
p in the square exponent can be discarded at that predecessor. -/
theorem strip {s c p e q b : ℕ} (hs : 1<s) (hp : p.Prime) (hp2 : p≠2)
    (he : 0<e) (hsc : s=c*p^e) (hq : q.Prime) (hb : 0<b) (hqr : s-1=q^b)
    (h : (s^2)^4-1∣2^(s^2)-1) : s-1 ∣ 2^(c^2)-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hqpred : q∣s-1 := hqr ▸ dvd_pow_self q hb.ne'
  have hqs : ¬q∣s := by
    intro hh
    have ht : q∣(s-1)+1 := by rwa [Nat.sub_add_cancel hs.le]
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqpred).mpr ht)
  have hsub : s-1∣2^(s^2)-1 :=
    ((Nat.sub_one_dvd_pow_sub_one s 2).trans (Nat.sub_one_dvd_pow_sub_one (s^2) 4)).trans h
  have hd := (order_test q _).mpr (hqpred.trans hsub)
  have hq0 : (2:ZMod q)≠0 := by
    intro hh
    have hper := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hh,zero_pow ((pow_pos (by omega : 0<s) 2).ne')] at hper
    exact zero_ne_one hper
  let : Fact p.Prime := ⟨hp⟩
  have hsp : p∣s := hsc ▸ (dvd_pow_self p he.ne').trans (dvd_mul_left _ _)
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hsp
  rw [show s=q^b+1 by omega] at hz
  push_cast at hz
  have hpd : ¬p∣orderOf (2:ZMod q) := by
    intro hh
    have hcon := hh.trans (ZMod.orderOf_dvd_card_sub_one hq0)
    have hq1 : (q:ZMod p)=1 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff q 1 p).mpr (Nat.modEq_of_dvd' hq.pos hcon).symm
    rw [hq1,one_pow,show (1:ZMod p)+1=2 by ring] at hz
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  have hc := (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right (e*2)
  have hred : orderOf (2:ZMod q)∣c^2 := by
    apply hc.dvd_of_dvd_mul_right
    simpa only [hsc,mul_pow,←pow_mul] using hd
  rw [hqr] at hsub ⊢
  have hres := HaslerPartial.prime_power_dvd_mersenne_order (pow_pos (by omega : 0<s) _)
    hq hb (fun hh => hqs (hq.dvd_of_dvd_pow hh)) hsub
  obtain ⟨t,ht⟩ := hred
  rw [ht,pow_mul]
  exact hres.trans (Nat.sub_one_dvd_pow_sub_one _ _)

private theorem divisors_of_36 {q : ℕ} (hq : q.Prime) (hd : q∣2^36-1) :
    q=3 ∨ q=5 ∨ q%3=1 := by
  let L : List ℕ := [3,3,3,5,7,13,19,37,73,109]
  have hL : q∣L.prod := hd
  have aux (l:List ℕ) (hprime : ∀ x∈l, Nat.Prime x) (hdiv : q∣l.prod) : q∈l := by
    induction l with
    | nil => exact (hq.not_dvd_one hdiv).elim
    | cons z l ih =>
      rcases hq.dvd_mul.mp hdiv with hz|hl
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hprime z List.mem_cons_self)).mp hz))
      · exact List.mem_cons_of_mem _ (ih (fun x hx => hprime x (List.mem_cons_of_mem _ hx)) hl)
  exact (by decide : ∀ z∈L, z=3 ∨ z=5 ∨ z%3=1) q (aux L (by decide) hL)

/-- All six-cofactor roots, including the entire twin-prime case, are
excluded when the root predecessor is a prime power. -/
theorem exclude_six {s p e q b : ℕ} (hp : p.Prime) (hp2 : p≠2) (he : 0<e)
    (hs : s=6*p^e) (hq : q.Prime) (hb : 0<b) (hqr : s-1=q^b) :
    ¬(s^2)^4-1∣2^(s^2)-1 := by
  intro h
  have hpp : 1<p^e := one_lt_pow₀ hp.one_lt he.ne'
  have hs1 : 1<s := by omega
  have hred := strip hs1 hp hp2 he hs hq hb hqr h
  have hd : q∣s-1 := hqr ▸ dvd_pow_self q hb.ne'
  have hmod : s≡0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr (hs ▸ (by decide : 3∣6).trans (dvd_mul_right _ _))
  rcases divisors_of_36 hq (hd.trans hred) with rfl|rfl|hqmod
  · change s%3=0%3 at hmod; omega
  · rw [hqr] at hred
    have hlow : b≤1 := by
      by_contra! hh
      exact (by decide : ¬5^2∣2^36-1) ((pow_dvd_pow 5 hh).trans hred)
    rw [show b=1 by omega,pow_one] at hqr
    omega
  · have hq' : q≡1 [MOD 3] := hqmod
    have hh : q^b ≡1 [MOD 3] := by simpa using hq'.pow b
    have h1 := hh.add_right 1
    rw [←hqr,Nat.sub_add_cancel hs1.le] at h1
    exact (by decide : ¬(0 ≡ 1+1 [MOD 3])) (hmod.symm.trans h1)

#print axioms strip
#print axioms exclude_six
end HaslerCubicRootPrimePower