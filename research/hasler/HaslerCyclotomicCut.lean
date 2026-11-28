import HaslerAurifeuilleOrder
import Batteries.Tactic.OpenPrivate
import Mathlib.NumberTheory.LegendreSymbol.Basic

open Finset

namespace HaslerCyclotomicCut

open private order_test from HaslerOrderInterface

/-- The value of Φ_(2 p^(j+1)) at b for odd primes p. -/
def block (b p j : ℕ) : ℕ := ((b^(p^j))^p + 1) / (b^(p^j) + 1)

private theorem times_base (b p j : ℕ) (ho : Odd p) :
    block b p j * (b^(p^j) + 1) = (b^(p^j))^p + 1 := by
  apply Nat.div_mul_cancel
  simpa using ho.nat_add_dvd_pow_add_pow (x:=b^(p^j)) (y:=1)

private theorem formula (b p j : ℕ) (ho : Odd p) {R : Type*} [CommRing R] :
    (block b p j : R) = ∑ i ∈ range p, ((-(b:R))^(p^j))^i := by
  have hj : Odd (p^j) := ho.pow
  have hint : (block b p j : ℤ) = ∑ i ∈ range p, ((-(b:ℤ))^(p^j))^i := by
    have h1 : (block b p j : ℤ) * ((b:ℤ)^(p^j)+1) = ((b:ℤ)^(p^j))^p + 1 := by
      exact_mod_cast times_base b p j ho
    have h2 := geom_sum_mul_neg ((-(b:ℤ))^(p^j)) p
    rw [hj.neg_pow,ho.neg_pow] at h2
    apply mul_right_cancel₀ (show (b:ℤ)^(p^j)+1 ≠ 0 by positivity)
    rw [h1,hj.neg_pow]
    linear_combination -h2
  simpa only [map_natCast,map_sum,map_pow,map_neg] using congrArg (Int.castRingHom R) hint

/-- An arbitrary composite divisor of the cyclotomic value can survive a
period lacking p^(j+1) only inside the ramified prime and the old factor. -/
theorem surviving_divisor {b p j n k : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : n ∣ block b p j) (hperiod : (-(b:ZMod n))^k = 1)
    (hbad : ¬p^(j+1) ∣ k) : n ∣ p ∧ n ∣ b^(p^j)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let z : ZMod n := -(b:ZMod n)
  have hs : ∑ i ∈ range p, (z^(p^j))^i = 0 := by
    rw [← formula b p j ho]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : z^(p^(j+1)) = 1 := by
    have h := geom_sum_mul (z^(p^j)) p
    rw [hs,zero_mul] at h
    rw [pow_succ p, pow_mul]
    linear_combination -h
  have hroot : z^(p^j) = 1 := by
    by_contra hn
    exact hbad ((orderOf_eq_prime_pow hn hpow) ▸ (orderOf_dvd_of_pow_eq_one hperiod))
  have hpn : n ∣ p := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [hroot,one_pow,sum_const,card_range,nsmul_one] using hs
  refine ⟨hpn,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  change (-(b:ZMod n))^(p^j) = 1 at hroot
  rw [(ho.pow : Odd (p^j)).neg_pow] at hroot
  push_cast
  linear_combination -hroot

/-- The intersection is exact, including all multiplicities of arbitrary
factors of the quartic and the possible ramification at p. -/
theorem gcd_formula {b p j N k : ℕ} (hp : p.Prime) (ho : Odd p)
    (hperiod : (-(b:ZMod N))^k = 1) (hbad : ¬p^(j+1) ∣ k) :
    N.gcd (block b p j) = (N.gcd p).gcd (b^(p^j)+1) := by
  apply Nat.dvd_antisymm
  · let g := N.gcd (block b p j)
    have hf : (-(b:ZMod g))^k = 1 := by
      simpa only [map_pow,map_neg,map_natCast,map_one] using
        congrArg (ZMod.castHom (Nat.gcd_dvd_left N (block b p j)) (ZMod g)) hperiod
    obtain ⟨hgp,hgb⟩ := surviving_divisor hp ho (Nat.gcd_dvd_right N _) hf hbad
    exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hgp) hgb
  · let g := (N.gcd p).gcd (b^(p^j)+1)
    have h1 : g ∣ N.gcd p := Nat.gcd_dvd_left _ _
    have hp0 := (ZMod.natCast_eq_zero_iff p g).mpr (h1.trans (Nat.gcd_dvd_right _ _))
    have hb0 := (ZMod.natCast_eq_zero_iff (b^(p^j)+1) g).mpr (Nat.gcd_dvd_right _ _)
    push_cast at hb0
    have hz : (-(b:ZMod g))^(p^j)=1 := by
      rw [(ho.pow : Odd (p^j)).neg_pow]
      linear_combination -hb0
    apply Nat.dvd_gcd (h1.trans (Nat.gcd_dvd_left _ _))
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [formula b p j ho,hz] using hp0)

/-- The complete quartic excludes every unramified part of every layer,
for each prime power missing from k. -/
theorem quartic {k a p j : ℕ} (he : Even k) (hp : p.Prime) (ho : Odd p)
    (hbad : ¬p^(j+1)∣k) (h : k^4-1 ∣ 2^k-1) :
    (k^4-1).gcd (block ((2^a)^2) p j) =
      ((k^4-1).gcd p).gcd (((2^a)^2)^(p^j)+1) := by
  apply gcd_formula hp ho _ hbad
  have ht := orderOf_dvd_iff_pow_eq_one.mp ((order_test _ _).mpr h)
  rw [he.neg_pow]
  push_cast
  rw [←pow_mul, ←pow_mul,show a*(2*k) = k*(a*2) by ring,pow_mul,ht,one_pow]

/-- At primes 3 modulo 4 the ramified exception is absent. -/
theorem disjoint {k a p j : ℕ} (he : Even k) (hp : p.Prime) (h4 : p%4=3)
    (hbad : ¬p^(j+1)∣k) (h : k^4-1∣2^k-1) :
    (k^4-1).Coprime (block ((2^a)^2) p j) := by
  let : Fact p.Prime := ⟨hp⟩
  change (k^4-1).gcd _ = 1
  rw [quartic he hp (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three h4)) hbad h]
  apply Nat.Coprime.gcd_eq_one
  apply Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _)
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hh := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hh
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=((2:ZMod p)^a)^(p^j)) _ h4
  rw [←pow_mul, mul_comm (p^j) 2, pow_mul]
  linear_combination hh


/-- Every unramified prime of the layer has precisely the indicated
prime-power order for the signed base. -/
theorem local_order {b p j q : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (hne : q ≠ p) (hd : q ∣ block b p j) :
    orderOf (-(b:ZMod q)) = p^(j+1) := by
  let z := -(b : ZMod q)
  have hs : ∑ i ∈ range p, (z^(p^j))^i = 0 := by
    rw [← formula b p j ho]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    have h := geom_sum_mul (z^(p^j)) p
    rw [hs,zero_mul] at h
    change z^(p^(j+1))=1
    rw [pow_succ p,pow_mul]
    linear_combination -h
  · by_contra hh
    have hqp := (surviving_divisor hp ho hd (pow_orderOf_eq_one z) hh).1
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)

/-- In the quadratic family every unramified prime transfers the complete
prime power to the order of 2. -/
theorem base_two_witness {p j q a : ℕ} (hp : p.Prime) (ho : Odd p)
    (hq : q.Prime) (hne : q ≠ p) (hd : q ∣ block ((2^a)^2) p j) :
    p^(j+1) ∣ orderOf (2 : ZMod q) := by
  let d := orderOf (2 : ZMod q)
  have he : Even (2*d) := ⟨d,by omega⟩
  have h2 : (-(((2^a)^2:ℕ):ZMod q))^(2*d) = 1 := by
    rw [he.neg_pow]
    push_cast
    rw [←pow_mul,←pow_mul,show a*(2*(2*d))=d*(a*4) by ring,pow_mul,pow_orderOf_eq_one,one_pow]
  have hper := orderOf_dvd_of_pow_eq_one h2
  rw [local_order hp ho hq hne hd] at hper
  exact (Nat.Coprime.pow_left (j+1) (Nat.coprime_two_right.mpr ho)).dvd_of_dvd_mul_left hper

private theorem convert_power (a p j : ℕ) :
    ((2^a)^2 : ℕ)^(p^j) = 2^(2*a*p^j) := by
  rw [←pow_mul,←pow_mul]
  congr 1
  ring

/-- The whole layer has full order 4 a p^(j+1), even when it is highly
composite. This forces all factors of the variable parameter a as well. -/
theorem full_order {a p j : ℕ} (ha : 0<a) (hp : p.Prime) (ho : Odd p) :
    orderOf (2 : ZMod (block ((2^a)^2) p j)) = 4*a*p^(j+1) := by
  let u := 2*a*p^j
  let Q := block ((2^a)^2) p j
  have hu : 2 ≤ u := by
    have hpp := Nat.one_le_pow j p hp.one_le
    dsimp [u]
    nlinarith [Nat.mul_le_mul_left (2*a) hpp]
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  have hn : 3*u ≤ u*p := by simpa [mul_comm] using Nat.mul_le_mul_left u hp3
  have hh := times_base ((2^a)^2) p j ho
  rw [convert_power,←pow_mul 2 (2*a*p^j) p] at hh
  change Q*(2^u+1) = 2^(u*p)+1 at hh
  have hlarge : 2^(u*p/3)+1 < Q := by
    have h0 (v : ℕ) : 2^v+1 ≤ 2^(v+1) := by
      rw [pow_succ]; have := Nat.one_le_pow v 2 (by decide); omega
    have hbound := Nat.mul_le_mul (h0 (u*p/3)) (h0 u)
    rw [←pow_add] at hbound
    have hex : u*p/3+1+(u+1) ≤ u*p := by omega
    have hlim := hbound.trans (Nat.pow_le_pow_right (by decide : 0<2) hex)
    by_contra! hnot
    have hh' := Nat.mul_le_mul_right (2^u+1) hnot
    omega
  have hpK := HaslerAurifeuilleOrder.full_period (n:=u*p)
    (Nat.mul_pos (by omega) hp.pos) (hh ▸ dvd_mul_right Q (2^u+1)) hlarge
  convert hpK using 1
  dsimp [u]
  rw [pow_succ]; ring

/-- A completely explicit family at the quadratic successor. All even k in
either residue class with 4 a p^(j+1) not dividing k fail its order test. -/
theorem quadratic_progression {k a p j : ℕ} (ha : 0<a) (hp : p.Prime) (ho : Odd p)
    (hr : k^2 ≡ ((2^a)^(p^(j+1)))^2 [MOD block ((2^a)^2) p j])
    (hbad : ¬4*a*p^(j+1)∣k) :
    ¬ orderOf (2 : ZMod (k^2+1))∣k := by
  intro htest
  let Q := block ((2^a)^2) p j
  have hh := times_base ((2^a)^2) p j ho
  have hpows : ((((2^a)^2)^p^j)^p:ℕ)=((2^a)^(p^(j+1)))^2 := by
    simp only [←pow_mul, pow_succ p j]
    congr 1
    ring
  rw [hpows] at hh
  have hd : Q ∣ ((2^a)^(p^(j+1)))^2+1 := hh ▸ dvd_mul_right _ _
  have hQ : Q ∣ k^2+1 := Nat.modEq_zero_iff_dvd.mp
    ((hr.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have ht := (order_test Q k).mpr (hQ.trans ((order_test _ _).mp htest))
  exact hbad ((full_order ha hp ho) ▸ ht)


private theorem quadratic_factor (a p j : ℕ) (ho : Odd p) :
    block ((2^a)^2) p j ∣ ((2^a)^(p^(j+1)))^2 + 1 := by
  have hh := times_base ((2^a)^2) p j ho
  have he : ((((2^a)^2)^p^j)^p:ℕ)=((2^a)^(p^(j+1)))^2 := by
    simp only [←pow_mul,pow_succ p j]
    congr 1
    ring
  rw [he] at hh
  exact hh ▸ dvd_mul_right _ _

/-- For each prescribed odd order prime and each exponent, there is a
prime in the quadratic successor of the explicit dyadic root below
which forces that entire prime power in the order of 2. -/
theorem fresh_prime (p j : ℕ) (hp : p.Prime) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ p^(j+1)<q ∧ q∣((2^(p-1))^(p^(j+1)))^2+1 ∧
      p^(j+1)∣orderOf (2:ZMod q) := by
  let a := p-1
  let Q := block ((2^a)^2) p j
  have ha : 0<a := Nat.sub_pos_of_lt hp.one_lt
  have hQ : Q≠1 := by
    intro h
    have hper := full_order (j:=j) ha hp ho
    change orderOf (2:ZMod Q)=4*a*p^(j+1) at hper
    rw [h] at hper
    have hone : (2:ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hone,orderOf_one] at hper
    have h1 := Nat.one_le_pow (j+1) p hp.one_le
    nlinarith [Nat.mul_le_mul_left (4*a) h1]
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hQ
  have hr := hd.trans (quadratic_factor a p j ho)
  have hqp : q ≠ p := by
    rintro rfl
    have hc := Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_two_left.mpr ho)
    have hc' : ((2^a)^(q^(j+1)))^2+1 ≡ 2 [MOD q] := by
      simpa only [one_pow] using ((hc.pow (q^(j+1))).pow 2).add_right 1
    have h2 : q ∣ 2 := (hc'.dvd_iff (dvd_refl _)).mp hr
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    obtain ⟨t,ht⟩ := ho
    omega
  let : Fact q.Prime := ⟨hq⟩
  have hloc := local_order hp ho hq hqp hd
  have hz : (-((((2^a)^2):ℕ):ZMod q)) ≠ 0 := by
    intro h
    rw [h,orderOf_zero] at hloc
    exact (pow_ne_zero _ hp.ne_zero) hloc.symm
  have hdiv := ZMod.orderOf_dvd_card_sub_one hz
  rw [hloc] at hdiv
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdiv
  exact ⟨q,hq,by have := hq.pos; omega,hr,base_two_witness hp ho hq hqp hd⟩

/-- In every residue class, even after specifying the odd order prime and
a lower bound for the witnessing prime, there is an entire progression
where the quadratic successor fails for this one local reason. -/
theorem progression_in_every_class {M c B p : ℕ} (hM : 0<M) (hp : p.Prime) (ho : Odd p) :
    ∃ j q r L : ℕ, q.Prime ∧ B<q ∧ 0<L ∧ p^(j+1)∣orderOf (2:ZMod q) ∧
      ∀ v : ℕ, let k := r + L*v
        k ≡ c [MOD M] ∧ q∣k^2+1 ∧ ¬p^(j+1)∣k ∧ ¬orderOf (2:ZMod (k^2+1))∣k := by
  let s := c+M
  let j := s+B
  let P := p^(j+1)
  let w := (2^(p-1))^P
  have hg : j < P := by
    have h := Nat.lt_two_pow_self (n:=j+1)
    have h' := Nat.pow_le_pow_left hp.two_le (j+1)
    dsimp [P]
    omega
  have hs : 0<s := by dsimp [s]; omega
  have hsmall : s<P := by dsimp [j] at hg; omega
  obtain ⟨q,hq,hl,hw,hd⟩ := fresh_prime p j hp ho
  change P<q at hl
  change q∣w^2+1 at hw
  have hc : (M*P).Coprime q := by
    apply Nat.Coprime.mul_left
    · apply hq.coprime_iff_not_dvd.mpr _ |>.symm
      intro hh
      have := Nat.le_of_dvd hM hh
      dsimp [s] at hsmall
      omega
    · apply hq.coprime_iff_not_dvd.mpr _ |>.symm
      intro hh
      have := Nat.le_of_dvd (by omega : 0<P) hh
      omega
  obtain ⟨r,hr,hqr⟩ := Nat.chineseRemainder hc s w
  let L := M*P*q
  have hL : 0<L := Nat.mul_pos (Nat.mul_pos hM (by omega)) hq.pos
  refine ⟨j,q,r,L,hq,by dsimp [j] at hg; omega,hL,hd,?_⟩
  intro v
  dsimp only
  have hshift (m : ℕ) (hm : m∣L) : r+L*v ≡ r [MOD m] := by
    have hv := Nat.modEq_zero_iff_dvd.mpr (hm.trans (dvd_mul_right L v))
    simpa using hv.add_left r
  have hr' := (hshift _ (dvd_mul_right (M*P) q)).trans hr
  have hclass : r+L*v ≡ c [MOD M] := by
    have hbase : s ≡ c [MOD M] := by dsimp [s,Nat.ModEq]; simp
    exact (hr'.of_dvd (dvd_mul_right M P)).trans hbase
  have hw' := (hshift _ (dvd_mul_left q (M*P))).trans hqr
  have hdiv : q ∣ (r+L*v)^2+1 := (((hw'.pow 2).add_right 1).dvd_iff dvd_rfl).mpr hw
  have hbad : ¬P∣r+L*v := by
    intro h
    have hdv := ((hr'.of_dvd (dvd_mul_left P M)).dvd_iff dvd_rfl).mp h
    exact (Nat.not_le_of_gt hsmall) (Nat.le_of_dvd hs hdv)
  refine ⟨hclass,hdiv,hbad,?_⟩
  intro hh
  exact hbad (hd.trans ((order_test q _).mpr (hdiv.trans ((order_test _ _).mp hh))))

#print axioms fresh_prime
#print axioms progression_in_every_class
#print axioms local_order
#print axioms base_two_witness
#print axioms full_order
#print axioms quadratic_progression
#print axioms surviving_divisor
#print axioms gcd_formula
#print axioms quartic
#print axioms disjoint

end HaslerCyclotomicCut