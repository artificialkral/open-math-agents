import HaslerRemainingH2
import HaslerOrderInterface

namespace HaslerLayerDescent

open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

private theorem split_mersenne (t : ℕ) :
    2^(2^(t+1))-1 = (2^(2^t)-1)*(2^(2^t)+1) := by
  rw [pow_succ 2 t,pow_mul,pow_two]
  have hp := Nat.one_le_pow (2^t) 2 (by decide)
  generalize (2:ℕ)^(2^t) = x at *
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  exact Nat.sub_eq_of_eq_add (by ring)

theorem order_at_fermat_factor {t q : ℕ} (hq : q.Prime) (hd : q ∣ 2^(2^t)+1) :
    orderOf (2 : ZMod q) = 2^(t+1) := by
  have he := dvd_pow_self 2 (pow_ne_zero t (by decide : (2:ℕ)≠0))
  have hn : q ≠ 2 := by rintro rfl; omega
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2<q) := ⟨by have := hq.two_le; omega⟩
  have h : (2 : ZMod q) ^ (2^t) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  apply orderOf_eq_prime_pow
  · rw [h]; exact ZMod.neg_one_ne_one
  · rw [pow_succ,pow_mul,h]; ring

private theorem fermat_factor_residue {t B : ℕ} (hB : B ∣ 2^(2^t)+1) :
    B ≡ 1 [MOD 2^(t+1)] := by
  apply modEq_one_of_prime_divisors (by rintro rfl; simp at hB)
  intro q hq hd
  have : Fact q.Prime := ⟨hq⟩
  have he := order_at_fermat_factor hq (hd.trans hB)
  have hn : (2:ZMod q) ≠ 0 := by
    intro hz
    rw [hz,orderOf_zero] at he
    have hq' := pow_pos (by decide : (0:ℕ)<2) (t+1)
    omega
  exact (Nat.modEq_of_dvd' hq.pos (he ▸ ZMod.orderOf_dvd_card_sub_one hn)).symm

/-- Every node of positive dyadic order has a strictly smaller predecessor
node. Its predecessor modulus is the canonical gcd with the lower Mersenne number. -/
theorem remove_highest_layer {k t : ℕ} (hk : 1<k)
    (hd : orderOf (2:ZMod (k-1))=2^(t+1)) (hdk : 2^(t+1) ∣ k) :
    let A := (k-1).gcd (2^(2^t)-1)
    ∃ B : ℕ, k-1=A*B ∧ 1<B ∧ B ∣ 2^(2^t)+1 ∧
      2^(t+1) ∣ A+1 ∧ A+1<k ∧ orderOf (2:ZMod A) ∣ 2^t ∧
      orderOf (2:ZMod A) ∣ A+1 ∧ A.Coprime B := by
  dsimp only
  let A := (k-1).gcd (2^(2^t)-1)
  have hg : A ∣ k-1 := Nat.gcd_dvd_left .. 
  have ha : A ∣ 2^(2^t)-1 := Nat.gcd_dvd_right ..
  have hao := (order_test A (2^t)).mpr ha
  obtain ⟨B,hab⟩ := hg
  have hA0 : A≠0 := by intro hh; rw [hh,zero_mul] at hab; omega
  have hdall := (order_test (k-1) (2^(t+1))).mp (hd ▸ dvd_refl _)
  rw [split_mersenne,mul_comm] at hdall
  have hdiv : k-1 ∣ (2^(2^t)+1)*A := dvd_mul_gcd_of_dvd_mul hdall
  rw [hab,mul_comm _ A,mul_dvd_mul_iff_left hA0] at hdiv
  have hBgt : 1<B := by
    by_contra! hh
    interval_cases B
    · simp at hab; omega
    · simp at hab
      have hbad : 2^(t+1) ∣ 2^t := hd ▸ hab ▸ hao
      exact (by have h := Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ)) |>.mp hbad; omega)
  have hbmod := fermat_factor_residue hdiv
  have hmod : k ≡ A+1 [MOD 2^(t+1)] := by
    have h := (hbmod.mul_left A).add_right 1
    simpa only [←hab,Nat.mul_one,Nat.sub_add_cancel hk.le] using h
  have hnode := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdk))
  refine ⟨B,hab,hBgt,hdiv,hnode,by change A+1<k; have hh : A*1<A*B := Nat.mul_lt_mul_of_pos_left hBgt (by omega); omega,hao,
    hao.trans ((pow_dvd_pow 2 (by omega : t≤t+1)).trans hnode),?_⟩
  by_contra hh
  obtain ⟨q,hq,hqa,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hdq := order_at_fermat_factor hq (hqb.trans hdiv)
  have hs := (order_test q (2^t)).mpr (hqa.trans ha)
  rw [hdq] at hs
  exact (by have h := Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ)) |>.mp hs; omega)

/-- Conversely every such attachment has exactly the stated order. -/
theorem attach_highest_layer {t A B : ℕ} (ha : A ∣ 2^(2^t)-1)
    (hb : B ∣ 2^(2^t)+1) (hB : 1<B) (hx : 2^(t+1) ∣ A+1) :
    orderOf (2:ZMod (A*B))=2^(t+1) ∧ 2^(t+1) ∣ A*B+1 := by
  have hM := Nat.mul_dvd_mul ha hb
  rw [←split_mersenne] at hM
  have hle := (order_test (A*B) (2^(t+1))).mpr hM
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (by omega : B≠1)
  have he := order_at_fermat_factor hq (hqd.trans hb)
  have hqAB : q ∣ A*B := hqd.trans (dvd_mul_left ..)
  have hrev := (order_test q _).mpr (hqAB.trans ((order_test (A*B) _).mp (dvd_refl _)))
  rw [he] at hrev
  have hm : A*B+1 ≡ A+1 [MOD 2^(t+1)] := by
    simpa only [Nat.mul_one] using ((fermat_factor_residue hb).mul_left A).add_right 1
  exact ⟨Nat.dvd_antisymm hle hrev,Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hx))⟩

/-- The height bound obtained by allowing each new order to be as large
as its parent node. -/
def tower : ℕ → ℕ
  | 0 => 2
  | n+1 => 2^(tower n)

/-- Uniform finiteness for each bound on the number of distinct predecessor
primes. Only the predecessor order test is needed. -/
theorem bounded_support {r k t : ℕ} (hk : 1<k)
    (hd : orderOf (2:ZMod (k-1))=2^t) (hdk : 2^t ∣ k)
    (hr : (k-1).primeFactors.card≤r) : k≤tower r := by
  induction r generalizing k t with
  | zero =>
    by_contra! h
    have hbig : 1<k-1 := by change 2<k at h; omega
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hbig.ne'
    have hm := hq.mem_primeFactors hqd (by omega : k-1≠0)
    have hc := Finset.card_pos.mpr ⟨q,hm⟩
    omega
  | succ r ih =>
    have htower (i : ℕ) : 2≤tower i := by
      induction i with
      | zero => decide
      | succ i ih =>
        exact (show (2:ℕ)^1 ≤ 2^(tower i) from Nat.pow_le_pow_right (by decide) (by omega))
    cases t with
    | zero =>
      have hdiv := (order_test (k-1) 1).mp (by rw [hd]; simp)
      have hk' : k-1=1 := Nat.dvd_one.mp hdiv
      have := htower (r+1); omega
    | succ t =>
      obtain ⟨B,hab,hB,_,hAx,hlt,hao,hnode,hcop⟩ := remove_highest_layer hk hd hdk
      let A := (k-1).gcd (2^(2^t)-1)
      have ha : A∣k-1 := Nat.gcd_dvd_left ..
      have hA : 0<A := Nat.pos_of_dvd_of_pos ha (by omega)
      obtain ⟨q,hq,hqb⟩ := Nat.exists_prime_and_dvd hB.ne'
      have hqa : ¬q∣A := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,h,hqb⟩) hcop
      have hqk := hq.mem_primeFactors (hqb.trans (hab ▸ dvd_mul_left B A)) (by omega : k-1≠0)
      have hss : A.primeFactors ⊂ (k-1).primeFactors := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primeFactors_mono ha (by omega),?_⟩
        intro h
        exact hqa (Nat.dvd_of_mem_primeFactors (h ▸ hqk))
      have hc := Finset.card_lt_card hss
      obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hao
      have bound : A+1≤tower r := ih (k:=A+1) (t:=i) (by omega)
        (by simpa using hi) (hi ▸ hnode) (by simpa using (show A.primeFactors.card≤r by omega))
      have hperiod := Nat.le_of_dvd (by omega : 0<A+1) hAx
      have hdiv := (order_test (k-1) (2^(t+1))).mp (hd ▸ dvd_refl _)
      have hp : 1<(2:ℕ)^(2^(t+1)) := one_lt_pow₀ (by decide) (by positivity)
      have hle := Nat.le_of_dvd (by omega : 0<2^(2^(t+1))-1) hdiv
      calc k ≤ 2^(2^(t+1)) := by omega
           _ ≤ tower (r+1) := Nat.pow_le_pow_right (by decide) (hperiod.trans bound)

end HaslerLayerDescent
#print axioms HaslerLayerDescent.order_at_fermat_factor
#print axioms HaslerLayerDescent.remove_highest_layer
#print axioms HaslerLayerDescent.attach_highest_layer
#print axioms HaslerLayerDescent.bounded_support
