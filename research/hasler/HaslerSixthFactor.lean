import HaslerSixFixedLayer
import HaslerSixPeriodCertificate

namespace HaslerSixthFactor
open HaslerSixFixedLayer (P)
open private order_test from HaslerOrderInterface

set_option exponentiation.threshold 2000000
set_option maxRecDepth 20000

/-- In this progression the full root predecessor cannot fit in the
first nonconstant Mersenne layer. The analytic size bound leaves
fewer than 972 indices for the arithmetic certificate. -/
theorem exceeds_first_layer {e : ℕ} (he : 0<e) (hprime : (6*P^e+1).Prime)
    (hh : ((6*P^e)^2)^4-1∣2^((6*P^e)^2)-1) : ¬6*P^e-1∣2^(36*P)-1 := by
  obtain ⟨h,heq,_,h44,_⟩ := HaslerSixFixedLayer.exponent_restrictions he hprime hh
  have hhpos : 0<h := by
    by_contra! H
    have hz : h=0 := by omega
    exact h44 (hz ▸ dvd_zero _)
  intro hd
  have hM : 1<2^(36*P) := one_lt_pow₀ (by decide : 1<2) (by decide : 36*P≠0)
  have hsize := Nat.le_of_dvd (by omega : 0<2^(36*P)-1) hd
  have hp := Nat.pow_le_pow_left (by decide : 2^15≤P) e
  rw [←pow_mul] at hp
  have hpow : 2^(15*e) ≤ 2^(36*P) := by omega
  have hbound : 15*e≤1572876 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
  have htest := HaslerSixPeriodCertificate.clear (i:=h-1) (by omega)
  apply htest
  have hex : e=108*(h-1)+109 := by omega
  rw [hex,pow_add,pow_mul P 108 (h-1)] at hd
  simpa only [P,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hd

/-- A missing lower p-power period is witnessed at a single rational
prime, even after retaining all the factors of the cofactor r. -/
theorem gap {n r p a j : ℕ} (hr : 0<r) (hp : p.Prime) (hc : n.Coprime (r*p^a))
    (hd : n∣2^(r*p^a)-1) (hn : ¬n∣2^(r*p^j)-1) :
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ p^(j+1)∣orderOf (2:ZMod q) := by
  have horder := (order_test _ _).mpr hd
  obtain ⟨x,y,hx,hy,hxy⟩ := dvd_mul.mp horder
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hy
  have hj : j < i := by
    by_contra! H
    apply hn
    apply (order_test _ _).mp
    rw [hxy,hi]
    exact Nat.mul_dvd_mul hx (pow_dvd_pow _ H)
  have hpi : p^(j+1)∣orderOf (2:ZMod n) := by
    rw [hxy,hi]
    exact (pow_dvd_pow _ hj).trans (dvd_mul_left _ _)
  exact HaslerPartial.prime_order_witness (Nat.mul_pos hr (pow_pos hp.pos _)) hc hd hp (Nat.succ_pos _) hpi

/-- Every remaining cofactor-six square with prime root successor
needs two distinct large primes in its root predecessor, in addition
to the four fixed small primes. Their local orders differ in p-depth. -/
theorem six_factors {p e : ℕ} (hp : p.Prime) (hp2 : p≠2) (he : 0<e)
    (hplus : (6*p^e+1).Prime) (hh : ((6*p^e)^2)^4-1∣2^((6*p^e)^2)-1) :
    let n := 6*p^e-1
    ∃ q v : ℕ, q.Prime ∧ v.Prime ∧ q≠v ∧ q∣n ∧ v∣n ∧
      P∣orderOf (2:ZMod q) ∧ orderOf (2:ZMod q)∣36*P ∧ P^2∣orderOf (2:ZMod v) ∧
      6≤n.primeFactors.card := by
  obtain ⟨hbase,_⟩ := HaslerSixSquare.prime_successor hp hp2 he hplus hh
  subst p
  let s := 6*P^e
  let n := s-1
  have h1 : 1<s := by dsimp [s]; have H := Nat.one_le_pow e P (by decide); omega
  have hE : s^2=36*P^(2*e) := by dsimp [s]; rw [mul_pow,←pow_mul,Nat.mul_comm e 2]; rfl
  have hC : n.Coprime (36*P^(2*e)) := by
    rw [←hE]; apply Nat.Coprime.pow_right
    dsimp [n]; conv_rhs => rw [←Nat.sub_add_cancel h1.le]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hD : n∣2^(36*P^(2*e))-1 := by
    rw [←hE]
    exact (Nat.sub_one_dvd_pow_sub_one s 8).trans (by simpa only [←pow_mul] using hh)
  have hnot : ¬n∣2^(36*P^1)-1 := by
    rw [pow_one]; exact exceeds_first_layer he hplus hh
  obtain ⟨q,hq,hqn,hqp,hqo,hsmall,_⟩ := HaslerSixSquare.five_factors hp hp2 he hplus hh
  obtain ⟨v,hv,hvn,hvo⟩ := gap (n:=n) (r:=36) (p:=P) (a:=2*e) (j:=1) (by decide) hp hC hD hnot
  have hne : q≠v := by
    rintro rfl
    exact (by decide : ¬P^2∣36*P) (hvo.trans hqo)
  have hper := (order_test v _).mpr (hvn.trans hD)
  have htwo : (2:ZMod v)≠0 := by
    intro hz
    have H := orderOf_dvd_iff_pow_eq_one.mp hper
    rw [hz,zero_pow (Nat.mul_pos (by decide : 0<36) (pow_pos hp.pos _)).ne'] at H
    have : Fact v.Prime := ⟨hv⟩
    exact zero_ne_one H
  have : Fact v.Prime := ⟨hv⟩
  have hL := Nat.le_of_dvd (by have := hv.one_lt; omega : 0<v-1) (hvo.trans (ZMod.orderOf_dvd_card_sub_one htwo))
  have hq0 : (2:ZMod q)≠0 := by
    intro hz
    have H := orderOf_dvd_iff_pow_eq_one.mp hqo
    rw [hz,zero_pow (by decide : 36*P≠0)] at H
    have : Fact q.Prime := ⟨hq⟩
    exact zero_ne_one H
  have : Fact q.Prime := ⟨hq⟩
  have hqL := Nat.le_of_dvd (by have := hq.one_lt; omega : 0<q-1) (hqp.trans (ZMod.orderOf_dvd_card_sub_one hq0))
  have hcard : ({5,13,37,109,q}:Finset ℕ).card=5 := by
    have h5 : 5≠q := by omega
    have h13 : 13≠q := by omega
    have h37 : 37≠q := by omega
    have h109 : 109≠q := by omega
    simp [h5,h13,h37,h109]
  have hmin : 109<P^(1+1) := by decide
  have hvset : v∉({5,13,37,109,q}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨by omega,by omega,by omega,by omega,hne.symm⟩
  have hsix := Finset.card_le_card (Finset.insert_subset (hv.mem_primeFactors hvn (by dsimp [n]; omega)) hsmall)
  rw [Finset.card_insert_of_notMem hvset,hcard] at hsix
  exact ⟨q,v,hq,hv,hne,hqn,hvn,hqp,hqo,hvo,hsix⟩

#print axioms exceeds_first_layer
#print axioms gap
#print axioms six_factors
end HaslerSixthFactor