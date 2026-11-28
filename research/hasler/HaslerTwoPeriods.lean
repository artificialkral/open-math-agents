import HaslerChain
import Mathlib.Tactic.Primality.Lucas

namespace HaslerTwoPeriods
open HaslerLayerSupport
open private prime_in_product from HaslerChain
open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap
open private subproducts mem_subproducts from HaslerSixCofactor

private theorem second {S : Finset ℕ} {d : ℕ} (hd : d∈S) (hr : S.card≤2) :
    ∃ e∈S, ∀ t∈S, t=d ∨ t=e := by
  by_cases h : ∃ e∈S,e≠d
  · obtain ⟨e,he,hed⟩ := h
    have hsmall : (S.erase d).card≤1 := by rw [Finset.card_erase_of_mem hd]; omega
    refine ⟨e,he,fun t ht ↦ ?_⟩
    by_cases htd : t=d
    · exact Or.inl htd
    · exact Or.inr ((Finset.card_le_one_iff.mp hsmall) (Finset.mem_erase.mpr ⟨htd,ht⟩) (Finset.mem_erase.mpr ⟨hed,he⟩))
  · exact ⟨d,hd,fun t ht ↦ Or.inl (by by_contra hn; exact h ⟨t,ht,hn⟩)⟩

private theorem block {n x d : ℕ} (hn : 0<n) (hpred : n∣2^(n+1)-1) (hx : x∣n)
    (ho : ∀q : ℕ,q.Prime → q∣x → orderOf (2:ZMod q)=d) :
    x∣2^d-1 ∧ x≡1 [MOD d] ∧ ∀ j : ℕ, 0<j → j<d → x.Coprime (2^j-1) := by
  refine ⟨?_,?_,?_⟩
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q i hq hi
    rcases Nat.eq_zero_or_pos i with rfl|hip
    · simp
    have hqx := (dvd_pow_self q hip.ne').trans hi
    have hqn := hqx.trans hx
    have hcop : ¬q∣n+1 := fun hh ↦ hq.not_dvd_one ((Nat.dvd_add_iff_right hqn).mpr hh)
    exact ho q hq hqx ▸ HaslerPartial.prime_power_dvd_mersenne_order (Nat.succ_pos n) hq hip hcop ((hi.trans hx).trans hpred)
  · apply modEq_one_of_prime_divisors (Nat.pos_of_dvd_of_pos hx hn).ne'
    intro q hq hqx
    have : Fact q.Prime := ⟨hq⟩
    have hp := orderOf_dvd_iff_pow_eq_one.mp ((order_test q (n+1)).mpr ((hqx.trans hx).trans hpred))
    have hne : (2:ZMod q)≠0 := by intro hh; rw [hh,zero_pow (Nat.succ_ne_zero n)] at hp; exact zero_ne_one hp
    exact (Nat.modEq_of_dvd' hq.pos (ho q hq hqx ▸ ZMod.orderOf_dvd_card_sub_one hne)).symm
  · intro j hj hjd
    by_contra hc
    obtain ⟨q,hq,hqx,hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hl := Nat.le_of_dvd hj ((order_test q j).mpr hqm)
    rw [ho q hq hqx] at hl
    omega

/-- With at most two distinct prime-modulus orders, any chosen order d
determines a split into complete prime-power blocks. The other order e
divides A+1 and d divides B+1. -/
theorem crossed {n d : ℕ} (hn : 0<n) (hpred : n∣2^(n+1)-1)
    (hr : (periods n).card≤2) (hd : d∈periods n) :
    ∃ A B e : ℕ, 1<A ∧ 0<B ∧ n=A*B ∧ A∣2^d-1 ∧ B∣2^e-1 ∧
      d∣B+1 ∧ e∣A+1 ∧ A≡1 [MOD d] ∧ B≡1 [MOD e] ∧
      (∀ j : ℕ,0<j → j<d → A.Coprime (2^j-1)) := by
  classical
  obtain ⟨e,he,htwo⟩ := second hd hr
  let Q := n.primeFactors.filter fun q ↦ orderOf (2:ZMod q)=d
  let A := ∏ q∈Q,q^(n.factorization q)
  let B := ∏ q∈n.primeFactors\Q,q^(n.factorization q)
  have hs : Q⊆n.primeFactors := Finset.filter_subset ..
  have hAB : n=A*B := (Nat.prod_primeFactors_pow_factorization hn.ne').trans
    ((Finset.prod_sdiff hs).symm.trans (mul_comm ..))
  have hA : A∣n := hAB ▸ dvd_mul_right _ _
  have hB : B∣n := hAB ▸ dvd_mul_left _ _
  obtain ⟨z,hz,hzo⟩ := Finset.mem_image.mp hd
  have hm : z∈Q := Finset.mem_filter.mpr ⟨hz,hzo⟩
  have hzA : z∣A := (dvd_pow_self z (Finsupp.mem_support_iff.mp
    (show z∈n.factorization.support from hz))).trans (Finset.dvd_prod_of_mem (fun t ↦ t^(n.factorization t)) hm)
  have hA1 := (Nat.prime_of_mem_primeFactors hz).one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hA hn) hzA)
  have ha := block hn hpred hA (d:=d) (fun q hq hqx ↦ (Finset.mem_filter.mp (prime_in_product hs hq hqx)).2)
  have hb := block hn hpred hB (d:=e) (by
    intro q hq hqx
    have hmem := Finset.mem_sdiff.mp (prime_in_product (Finset.sdiff_subset : n.primeFactors\Q⊆n.primeFactors) hq hqx)
    exact (htwo _ (Finset.mem_image.mpr ⟨q,hmem.1,rfl⟩)).resolve_left
      (fun h ↦ hmem.2 (Finset.mem_filter.mpr ⟨hmem.1,h⟩)))
  have local_dvd {f : ℕ} (hf : f∈periods n) : f∣n+1 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
    exact (order_test _ _).mpr ((Nat.dvd_of_mem_primeFactors hq).trans hpred)
  have hdb := (ha.2.1.mul_right B).add_right 1
  rw [←hAB,one_mul] at hdb
  have hea := (hb.2.1.mul_left A).add_right 1
  rw [←hAB,mul_one] at hea
  exact ⟨A,B,e,hA1,Nat.pos_of_dvd_of_pos hB hn,hAB,ha.1,hb.1,
    Nat.modEq_zero_iff_dvd.mp (hdb.symm.trans (Nat.modEq_zero_iff_dvd.mpr (local_dvd hd))),
    Nat.modEq_zero_iff_dvd.mp (hea.symm.trans (Nat.modEq_zero_iff_dvd.mpr (local_dvd he))),ha.2.1,hb.2.1,ha.2.2⟩

/-- The presence of one fixed order bounds the whole predecessor,
even when the two orders are incomparable and both blocks are composite. -/
theorem bounded {n d : ℕ} (hn : 0<n) (hp : n∣2^(n+1)-1)
    (hr : (periods n).card≤2) (hd : d∈periods n) :
    n≤(2^d-1)*(2^(2^d)-1) := by
  obtain ⟨A,B,e,hA,hB,hAB,hAd,hBe,_,heA,_⟩ := crossed hn hp hr hd
  have hd0 : d≠0 := by rintro rfl; simp at hAd; obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hd; have hw := (order_test q (n+1)).mpr ((Nat.dvd_of_mem_primeFactors hq).trans hp); rw [heq] at hw; omega
  have hd1 := one_lt_pow₀ (by decide : 1<2) hd0
  have ha := Nat.le_of_dvd (by omega : 0<2^d-1) hAd
  have he := Nat.le_of_dvd (Nat.succ_pos A) heA
  have he0 : 0<e := Nat.pos_of_dvd_of_pos heA (Nat.succ_pos A)
  have he1 := one_lt_pow₀ (by decide : 1<2) he0.ne'
  have hb := Nat.le_of_dvd (by omega : 0<2^e-1) hBe
  have hu := Nat.pow_le_pow_right (by decide : 0<2) (by omega : e≤2^d)
  rw [hAB]
  exact Nat.mul_le_mul ha (by omega)

#print axioms crossed
#print axioms bounded
end HaslerTwoPeriods