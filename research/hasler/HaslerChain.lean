import HaslerFourLayers

set_option exponentiation.threshold 4096

namespace HaslerChain
open HaslerLayerSupport
open private order_test from HaslerOrderInterface
open private mem_periods mono from HaslerLayerSupport
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- The prime-modulus orders are totally ordered by divisibility. -/
def ordered (n : ℕ) : Prop :=
  ∀ d∈periods n, ∀ e∈periods n, d∣e ∨ e∣d

private theorem saturated {n D : ℕ} (hn : 0<n) (hp : n∣2^(n+1)-1)
    (hd : ∀ d∈periods n, d∣D) : n∣2^D-1 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q j hq hj
  rcases Nat.eq_zero_or_pos j with rfl|hjpos
  · simp
  have hqn := (dvd_pow_self q hjpos.ne').trans hj
  have hqk : ¬ q∣n+1 := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_right hqn).mpr h)
  have hsat := HaslerPartial.prime_power_dvd_mersenne_order (Nat.succ_pos n) hq hjpos hqk (hj.trans hp)
  exact hsat.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (hd _ (mem_periods hn hq hqn)))

private theorem prime_in_product {n q : ℕ} {L : Finset ℕ} (hL : L⊆n.primeFactors)
    (hq : q.Prime) (hd : q∣∏ p∈L,p^(n.factorization p)) : q∈L := by
  obtain ⟨p,hp,hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (hL hp))).mp
    (hq.dvd_of_dvd_pow hqp)
  exact he ▸ hp

/-- Removing the largest local order gives another genuine predecessor node.
This holds for arbitrary chains of local orders, including orders with odd factors. -/
theorem descend {n : ℕ} (hn : 1<n) (hp : n∣2^(n+1)-1) (hc : ordered n) :
    ∃ A B D : ℕ, 0<A ∧ 1<B ∧ n=A*B ∧ D∣A+1 ∧
      orderOf (2:ZMod n)=D ∧ A∣2^(A+1)-1 ∧ ordered A ∧
      (periods A).card < (periods n).card ∧
      (∀ q : ℕ, q.Prime → q∣B → orderOf (2:ZMod q)=D) := by
  classical
  obtain ⟨z,hz,hzn⟩ := Nat.exists_prime_and_dvd hn.ne'
  let S := periods n
  have hnS : S.Nonempty := ⟨_,mem_periods (by omega) hz hzn⟩
  let D := S.max' hnS
  have hDm : D∈periods n := Finset.max'_mem S hnS
  have hlocal (d) (hh : d∈periods n) : d∣n+1 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hh
    exact (order_test q (n+1)).mpr ((Nat.dvd_of_mem_primeFactors hq).trans hp)
  have hmax (d) (hh : d∈periods n) : d∣D := by
    rcases hc d hh D hDm with h|h
    · exact h
    have hl := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hlocal d hh) (Nat.succ_pos n)) h
    exact (Nat.le_antisymm (Finset.le_max' S d hh) hl) ▸ dvd_refl D
  have hwhole := saturated (by omega : 0<n) hp hmax
  let T := n.primeFactors.filter fun q => orderOf (2:ZMod q)=D
  let A := ∏ q∈n.primeFactors \ T, q^(n.factorization q)
  let B := ∏ q∈T, q^(n.factorization q)
  have hTS : T⊆n.primeFactors := Finset.filter_subset .. 
  have heq : n=A*B := (Nat.prod_primeFactors_pow_factorization (by omega : n≠0)).trans (Finset.prod_sdiff hTS).symm
  have ha : A∣n := heq ▸ dvd_mul_right .. 
  have hB : B∣n := heq ▸ dvd_mul_left .. 
  have hA0 := Nat.pos_of_dvd_of_pos ha (by omega : 0<n)
  have hB0 := Nat.pos_of_dvd_of_pos hB (by omega : 0<n)
  have hqb (q) (hq : q.Prime) (hqd : q∣B) : orderOf (2:ZMod q)=D :=
    (Finset.mem_filter.mp (prime_in_product hTS hq hqd)).2
  obtain ⟨q,hq,ho⟩ := Finset.mem_image.mp hDm
  have hqT : q∈T := Finset.mem_filter.mpr ⟨hq,ho⟩
  have hqB : q∣B := (dvd_pow_self q (Finsupp.mem_support_iff.mp (show q∈n.factorization.support from hq))).trans
    (Finset.dvd_prod_of_mem (fun p => p^(n.factorization p)) hqT)
  have hBgt := (Nat.prime_of_mem_primeFactors hq).one_lt.trans_le (Nat.le_of_dvd hB0 hqB)
  have hres : B ≡ 1 [MOD D] := by
    apply modEq_one_of_prime_divisors hB0.ne'
    intro p hpr hpb
    have : Fact p.Prime := ⟨hpr⟩
    have hpow := orderOf_dvd_iff_pow_eq_one.mp ((order_test p (n+1)).mpr ((hpb.trans hB).trans hp))
    have hNZ : (2:ZMod p)≠0 := by intro he; rw [he,zero_pow (Nat.succ_ne_zero _)] at hpow; exact zero_ne_one hpow
    exact (Nat.modEq_of_dvd' hpr.pos (hqb p hpr hpb ▸ ZMod.orderOf_dvd_card_sub_one hNZ)).symm
  have hnode : D∣A+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hm := (hres.mul_left A).add_right 1
    rw [←heq,mul_one] at hm
    exact hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr (hlocal D hDm))
  have hAord := (order_test A D).mpr (ha.trans hwhole)
  have hDn := (order_test q _).mpr ((Nat.dvd_of_mem_primeFactors hq).trans ((order_test n _).mp (dvd_refl _)))
  have hsub := mono ha (by omega : n≠0)
  refine ⟨A,B,D,hA0,hBgt,heq,hnode,Nat.dvd_antisymm ((order_test n D).mpr hwhole) (ho ▸ hDn),
    (order_test A _).mp (hAord.trans hnode),fun a h b hb => hc a (hsub h) b (hsub hb),
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩),hqb⟩
  intro same
  obtain ⟨p,hpA,hpn⟩ := Finset.mem_image.mp (show D∈periods A from same ▸ hDm)
  have hmem := prime_in_product (Finset.sdiff_subset : n.primeFactors \ T ⊆ n.primeFactors)
    (Nat.prime_of_mem_primeFactors hpA) (Nat.dvd_of_mem_primeFactors hpA)
  have hm := Finset.mem_sdiff.mp hmem
  exact hm.2 (Finset.mem_filter.mpr ⟨hm.1,hpn⟩)

private theorem rank_step {r M n : ℕ}
    (prev : ∀ a : ℕ, 0<a → a∣2^(a+1)-1 → ordered a → (periods a).card≤r → a+1∣M)
    (hn : 0<n) (hp : n∣2^(n+1)-1) (hc : ordered n) (hr : (periods n).card≤r+1) :
    n∣2^M-1 := by
  by_cases hn1 : n=1
  · simp [hn1]
  obtain ⟨A,B,D,hA,_,_,hDA,hd,hpA,hcA,hlt,_⟩ := descend (by omega : 1<n) hp hc
  exact (order_test n M).mp (hd ▸ hDA.trans (prev A hA hpA hcA (by omega)))

private theorem rank_zero {n : ℕ} (hn : 0<n) (hr : (periods n).card≤0) : n=1 := by
  by_contra h
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd h
  have hc := Finset.card_pos.mpr ⟨_,mem_periods hn hq hqd⟩
  omega

private theorem rank_one {n : ℕ} (hn : 0<n) (hp : n∣2^(n+1)-1) (hc : ordered n)
    (hr : (periods n).card≤1) : n+1∣4 := by
  have hdiv : n∣3 := rank_step (r:=0) (M:=2)
    (fun a ha _ _ hh => by rw [rank_zero ha hh]) hn hp hc hr
  rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with rfl|rfl <;> decide

open private subproducts mem_subproducts from HaslerSixCofactor

private theorem rank_two {n : ℕ} (hn : 0<n) (hp : n∣2^(n+1)-1) (hc : ordered n)
    (hr : (periods n).card≤2) : n+1∣16 := by
  have hdiv : n∣15 := rank_step (r:=1) (M:=4) (fun _ => rank_one) hn hp hc hr
  have hm := mem_subproducts [3,5] (by decide) hdiv
  have check : ∀ x∈subproducts [3,5], x∣2^(x+1)-1 → x+1∣16 := by decide
  exact check n hm hp

/-- All chain predecessors with three or fewer local periods divide 65535. -/
theorem three_orders {n : ℕ} (hn : 0<n) (hp : n∣2^(n+1)-1) (hc : ordered n)
    (hr : (periods n).card≤3) : n∣65535 :=
  rank_step (r:=2) (M:=16) (fun _ => rank_two) hn hp hc hr

/-- Four comparable local orders leave just one non-dyadic order, 3856.
Its entire new factor lies in the primitive 3856-th cyclotomic layer. -/
theorem four_orders {k : ℕ} (hk : 1<k) (h : k^4-1∣2^k-1) (hc : ordered (k-1))
    (hr : (periods (k-1)).card≤4) :
    k=16 ∨ k=256 ∨ k=65536 ∨
    (orderOf (2:ZMod (k-1))=3856 ∧ ∃ B : ℕ, 1<B ∧ k=3855*B+1 ∧
       B∣(2^1928+1)/257 ∧ ∀ q : ℕ, q.Prime → q∣B → orderOf (2:ZMod q)=3856) := by
  let n := k-1
  have hk' : n+1=k := Nat.sub_add_cancel hk.le
  have hn : 1<n := by
    by_contra! hn'
    have h2 : k=2 := by omega
    rw [h2] at h; exact (by decide : ¬ (2:ℕ)^4-1∣2^2-1) h
  have hpred : n∣2^(n+1)-1 := hk' ▸ HaslerPartial.sub_one_dvd_of_divisibility h
  obtain ⟨A,B,D,hA,hB,hab,hDA,hD,hpA,hcA,hc',hqB⟩ := descend hn hpred hc
  change (periods n).card≤4 at hr
  have hlim := three_orders hA hpA hcA (by omega : (periods A).card≤3)
  have hmem := mem_subproducts [3,5,17,257] (by decide) hlim
  have cert : ∀ a∈subproducts [3,5,17,257], a∣2^(a+1)-1 → a+1∣65536 ∨ a=3855 := by decide +kernel
  have finish (hdy : D∣2^16) : k=16 ∨ k=256 ∨ k=65536 := by
    obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdy
    exact HaslerFourLayers.classification hk (hD.trans ht) hr h
  by_cases hdy : D∣2^16
  · exact (finish hdy).imp_right (fun hh => hh.imp_right Or.inl)
  right; right; right
  rcases cert A hmem hpA with hx|hfix
  · exact (hdy (hDA.trans hx)).elim
  subst A
  have h257 : 257∣n := (show (257:ℕ)∣3855 by decide).trans (hab ▸ dvd_mul_right ..)
  have h16 : 16∣D := by
    have hp := (order_test 257 D).mpr (h257.trans ((order_test n D).mp (hD ▸ dvd_refl _)))
    rwa [HaslerLayerDescent.order_at_fermat_factor (t:=3) (by decide : Nat.Prime 257) (by decide)] at hp
  obtain ⟨z,hz⟩ := h16
  have hz' : z∣241 := (mul_dvd_mul_iff_left (by decide : (16:ℕ)≠0)).mp (show 16*z∣16*241 from hz ▸ hDA)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 241)).mp hz' with rfl|rfl
  · exact (hdy (hz ▸ (by decide : 16*1∣2^16))).elim
  have hDD : D=3856 := hz
  rw [hDD] at hD hqB
  have hfull : B ∣ 2^3856-1 := (show B∣n from hab ▸ dvd_mul_left ..).trans ((order_test n _).mp (hD ▸ dvd_refl _))
  have hcop (m L : ℕ) (hm : m∣2^L-1) (hL : ¬3856∣L) : B.Coprime m := by
    by_contra hn'
    obtain ⟨q,hq,hqb,hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn'
    exact hL (hqB q hq hqb ▸ (order_test q L).mpr (hqm.trans hm))
  have c1 := hcop (2^1928-1) 1928 (dvd_refl _) (by decide)
  have c2 := hcop 257 16 (by decide) (by decide)
  change B∣(2^1928-1)*(257*((2^1928+1)/257)) at hfull
  exact ⟨hD,B,hB,by omega,c2.dvd_mul_left.mp (c1.dvd_mul_left.mp hfull),hqB⟩

end HaslerChain
#print axioms HaslerChain.three_orders
#print axioms HaslerChain.four_orders
#print axioms HaslerChain.descend