import HaslerH1RootCofactor

namespace HaslerH1MersenneCore

open HaslerLayerSupport
open private root_test from HaslerH1RootDescent
open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap
open private mem_periods from HaslerLayerSupport

/-- A full Mersenne divisor contains the entire power of each of its primes
in the root predecessor. Every prime in the complementary factor has order
outside the divisors of the Mersenne index. -/
theorem saturated_core {s j M b B : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hM : 2^b-1=M) (he : s-1=M*B) :
    M.Coprime B ∧ ∀ q : ℕ, q.Prime → q∣B → ¬orderOf (2:ZMod q)∣b := by
  have hMn : M∣s-1 := ⟨B,he⟩
  have hBn : B∣s-1 := he ▸ dvd_mul_left B M
  have hMpos := Nat.pos_of_dvd_of_pos hMn (Nat.sub_pos_of_lt hs)
  have hroot := root_test hs h
  rw [Nat.sub_add_cancel hs.le] at hroot
  have outside (q : ℕ) (hq : q.Prime) (hqB : q∣B) : ¬orderOf (2:ZMod q)∣b := by
    intro hd
    have hqn := hqB.trans hBn
    have hqs : ¬q∣s := by
      intro hh
      have hh' : q∣(s-1)+1 := by rwa [Nat.sub_add_cancel hs.le]
      exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqn).mpr hh')
    have hhigh : q^(M.factorization q+1)∣s-1 := by
      rw [he,pow_succ]
      exact Nat.mul_dvd_mul (Nat.ordProj_dvd M q) hqB
    have hsat := HaslerPartial.prime_power_dvd_mersenne_order (pow_pos (lt_trans Nat.zero_lt_one hs) j)
      hq (Nat.succ_pos _) (fun hh ↦ hqs (hq.dvd_of_dvd_pow hh)) (hhigh.trans hroot)
    apply Nat.pow_succ_factorization_not_dvd hMpos.ne' hq
    simpa only [hM] using hsat.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)
  refine ⟨?_,outside⟩
  by_contra hc
  obtain ⟨q,hq,hqM,hqB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact outside q hq hqB ((order_test q b).mpr (by simpa only [hM] using hqM))

/-- An odd divisor of the root forces a prime of the complementary block
which is not one modulo that divisor. -/
private theorem nontrivial_residue {s M b B p : ℕ} (hs : 1<s) (hp : p.Prime)
    (hp2 : p≠2) (hps : p∣s) (hM : 2^b-1=M) (he : s-1=M*B) :
    ∃ r : ℕ, r.Prime ∧ r∣B ∧ ¬ r ≡ 1 [MOD p] := by
  have hBn : B∣s-1 := he ▸ dvd_mul_left B M
  have hBpos := Nat.pos_of_dvd_of_pos hBn (Nat.sub_pos_of_lt hs)
  by_contra hall
  have hm : B ≡ 1 [MOD p] := by
    apply modEq_one_of_prime_divisors hBpos.ne'
    intro r hr hrB
    by_contra hn
    exact hall ⟨r,hr,hrB,hn⟩
  have hred := (hm.mul_left M).add_right 1
  change M*B+1 ≡ M*1+1 [MOD p] at hred
  rw [←he,Nat.sub_add_cancel hs.le,mul_one,←hM,
    Nat.sub_add_cancel (Nat.one_le_pow b 2 (by decide))] at hred
  have hpd : p∣2^b := Nat.modEq_zero_iff_dvd.mp (hred.symm.trans (Nat.modEq_zero_iff_dvd.mpr hps))
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd))

/-- An odd prime power in the global order that is missing from the
Mersenne index requires two distinct primes in the complementary block.
One realizes the whole prime power, while the other is not even one
modulo its prime. Both local orders fail to divide the core index. -/
theorem opposite_witnesses {s j M b B p e : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hM : 2^b-1=M) (he : s-1=M*B) (hp : p.Prime) (hp2 : p≠2) (hepos : 0<e)
    (ho : p^e∣orderOf (2:ZMod (s-1))) (hb : ¬p^e∣b) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q∣B ∧ r∣B ∧ q≠r ∧
      (¬q∣M) ∧ (¬r∣M) ∧ (¬orderOf (2:ZMod q)∣b) ∧ (¬orderOf (2:ZMod r)∣b) ∧
      p^e∣orderOf (2:ZMod q) ∧ (¬r ≡ 1 [MOD p]) ∧ ¬p∣orderOf (2:ZMod r) := by
  have hroot := root_test hs h
  rw [Nat.sub_add_cancel hs.le] at hroot
  have hcp : (s-1).Coprime s := by
    conv_rhs => rw [←Nat.sub_add_cancel hs.le]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hps : p∣s := hp.dvd_of_dvd_pow ((dvd_pow_self p hepos.ne').trans
    (ho.trans ((order_test (s-1) (s^j)).mpr hroot)))
  obtain ⟨q,hq,hqn,hqo⟩ := HaslerPartial.prime_order_witness (pow_pos (lt_trans Nat.zero_lt_one hs) j)
    (hcp.pow_right j) hroot hp hepos ho
  have hnotQ : ¬q∣M := fun hd ↦ hb (hqo.trans ((order_test q b).mpr (by simpa only [hM] using hd)))
  have hqB := (hq.dvd_mul.mp (show q∣M*B by rwa [←he])).resolve_left hnotQ
  obtain ⟨r,hr,hrB,hres⟩ := nontrivial_residue hs hp hp2 hps hM he
  obtain ⟨hcop,hout⟩ := saturated_core hs h hM he
  have hnotR : ¬r∣M := fun hd ↦ hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd hrB)
  have hrn := hrB.trans (show B∣s-1 from he ▸ dvd_mul_left B M)
  let : Fact r.Prime := ⟨hr⟩
  have hpow := orderOf_dvd_iff_pow_eq_one.mp ((order_test r (s^j)).mpr (hrn.trans hroot))
  have hn : (2:ZMod r)≠0 := by
    intro hh
    rw [hh,zero_pow (pow_ne_zero _ (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hs)))] at hpow
    exact zero_ne_one hpow
  have hrord : ¬p∣orderOf (2:ZMod r) := fun hd ↦ hres
    (Nat.modEq_of_dvd' hr.pos (hd.trans (ZMod.orderOf_dvd_card_sub_one hn))).symm
  have hne : q≠r := by
    rintro rfl
    exact hrord ((dvd_pow_self p hepos.ne').trans hqo)
  exact ⟨q,r,hq,hr,hqB,hrB,hne,hnotQ,hnotR,hout q hq hqB,hout r hr hrB,hqo,hres,hrord⟩

/-- The two prime witnesses contribute two genuinely different orders
outside the divisors of the core index, regardless of the number of
local orders already present inside the core. -/
theorem two_outside {s j M b B p e : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hM : 2^b-1=M) (he : s-1=M*B) (hp : p.Prime) (hp2 : p≠2) (hepos : 0<e)
    (ho : p^e∣orderOf (2:ZMod (s-1))) (hb : ¬p^e∣b) :
    2≤((periods (s-1)).filter (fun d ↦ ¬d∣b)).card := by
  obtain ⟨q,r,hq,hr,hqB,hrB,_,_,_,hqo,hro,hpe,_,hrp⟩ :=
    opposite_witnesses hs h hM he hp hp2 hepos ho hb
  have hBn : B∣s-1 := he ▸ dvd_mul_left B M
  let T := (periods (s-1)).filter (fun d ↦ ¬d∣b)
  have hqt : orderOf (2:ZMod q)∈T := Finset.mem_filter.mpr
    ⟨mem_periods (Nat.sub_pos_of_lt hs) hq (hqB.trans hBn),hqo⟩
  have hrt : orderOf (2:ZMod r)∈T := Finset.mem_filter.mpr
    ⟨mem_periods (Nat.sub_pos_of_lt hs) hr (hrB.trans hBn),hro⟩
  change 2≤T.card
  by_contra hsmall
  have heq := (Finset.card_le_one_iff.mp (show T.card≤1 by omega)) hqt hrt
  exact hrp (heq ▸ (dvd_pow_self p hepos.ne').trans hpe)

/-- The global order cannot extend a complete Mersenne index by a positive
power of a single odd prime. There is no restriction on the number or
comparability of the local orders. -/
theorem no_odd_extension {s j b p a : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hp : p.Prime) (hp2 : p≠2) (ha : 0<a) (hd : orderOf (2:ZMod (s-1))=b*p^a) :
    ¬2^b-1∣s-1 := by
  rintro ⟨B,he⟩
  have hroot := root_test hs h
  rw [Nat.sub_add_cancel hs.le] at hroot
  have hpD : p∣orderOf (2:ZMod (s-1)) := by
    rw [hd]
    exact (dvd_pow_self p ha.ne').trans (dvd_mul_left _ _)
  have hps : p∣s := hp.dvd_of_dvd_pow (hpD.trans ((order_test (s-1) (s^j)).mpr hroot))
  obtain ⟨r,hr,hrB,hres⟩ := nontrivial_residue hs hp hp2 hps rfl he
  have hrn := hrB.trans (show B∣s-1 from he ▸ dvd_mul_left B (2^b-1))
  have hrout := (saturated_core hs h rfl he).2 r hr hrB
  let : Fact r.Prime := ⟨hr⟩
  have hpow := orderOf_dvd_iff_pow_eq_one.mp ((order_test r (s^j)).mpr (hrn.trans hroot))
  have hn : (2:ZMod r)≠0 := by
    intro hh
    rw [hh,zero_pow (pow_ne_zero _ (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hs)))] at hpow
    exact zero_ne_one hpow
  have hnr : ¬p∣orderOf (2:ZMod r) := fun hh ↦ hres
    (Nat.modEq_of_dvd' hr.pos (hh.trans (ZMod.orderOf_dvd_card_sub_one hn))).symm
  have hdiv := (order_test r _).mpr (hrn.trans ((order_test (s-1) _).mp
    (dvd_refl (orderOf (2:ZMod (s-1))))))
  rw [hd] at hdiv
  exact hrout (((hp.coprime_iff_not_dvd.mpr hnr).symm.pow_right a).dvd_of_dvd_mul_right hdiv)

/-- For every odd prime dividing the actual global order d, the complete
Mersenne number of index d/p is missing from the root predecessor. -/
theorem missing_at_quotient {s j p : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hp : p.Prime) (hp2 : p≠2) (hd : p∣orderOf (2:ZMod (s-1))) :
    ¬2^(orderOf (2:ZMod (s-1))/p)-1∣s-1 := by
  apply no_odd_extension hs h hp hp2 (by decide : 0<1)
  rw [pow_one,Nat.div_mul_cancel hd]

#print axioms saturated_core
#print axioms opposite_witnesses
#print axioms two_outside
#print axioms no_odd_extension
#print axioms missing_at_quotient

end HaslerH1MersenneCore
