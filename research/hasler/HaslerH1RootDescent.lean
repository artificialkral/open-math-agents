import HaslerTwoPeriodsSmall

namespace HaslerH1RootDescent
open HaslerLayerSupport HaslerChain
open private order_test from HaslerOrderInterface
open private mem_periods mono from HaslerLayerSupport
open private modEq_one_of_prime_divisors from HaslerQuadraticGap
open private prime_in_product rank_zero from HaslerChain
open private subproducts mem_subproducts from HaslerSixCofactor
open private passed successorTests from HaslerTwoPeriodsSmall

private theorem saturated {n D j : ℕ} (hn : 0<n) (hp : n∣2^((n+1)^j)-1)
    (hd : ∀ d∈periods n, d∣D) : n∣2^D-1 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q l hq hj
  rcases Nat.eq_zero_or_pos l with rfl|hjpos
  · simp
  have hqn := (dvd_pow_self q hjpos.ne').trans hj
  have hqk : ¬ q∣n+1 := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_right hqn).mpr h)
  have hsat := HaslerPartial.prime_power_dvd_mersenne_order (pow_pos (Nat.succ_pos n) j) hq hjpos (fun hqnj ↦ hqk (hq.dvd_of_dvd_pow hqnj)) (hj.trans hp)
  exact hsat.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (hd _ (mem_periods hn hq hqn)))

/-- Descent with a power exponent at the root predecessor. The rank strictly
decreases, and the exponent j is preserved at every step. -/
theorem descend {n j : ℕ} (hn : 1<n) (hp : n∣2^((n+1)^j)-1) (hc : ordered n) :
    ∃ A B D : ℕ, 0<A ∧ 1<B ∧ n=A*B ∧ D∣(A+1)^j ∧
      orderOf (2:ZMod n)=D ∧ A∣2^((A+1)^j)-1 ∧ ordered A ∧
      (periods A).card < (periods n).card ∧
      (∀ q : ℕ, q.Prime → q∣B → orderOf (2:ZMod q)=D) := by
  classical
  obtain ⟨z,hz,hzn⟩ := Nat.exists_prime_and_dvd hn.ne'
  let S := periods n
  have hnS : S.Nonempty := ⟨_,mem_periods (by omega) hz hzn⟩
  let D := S.max' hnS
  have hDm : D∈periods n := Finset.max'_mem S hnS
  have hlocal (d) (hh : d∈periods n) : d∣(n+1)^j := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hh
    exact (order_test q ((n+1)^j)).mpr ((Nat.dvd_of_mem_primeFactors hq).trans hp)
  have hmax (d) (hh : d∈periods n) : d∣D := by
    rcases hc d hh D hDm with h|h
    · exact h
    have hl := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hlocal d hh) (pow_pos (Nat.succ_pos n) j)) h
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
    have hpow := orderOf_dvd_iff_pow_eq_one.mp ((order_test p ((n+1)^j)).mpr ((hpb.trans hB).trans hp))
    have hNZ : (2:ZMod p)≠0 := by intro he; rw [he,zero_pow (pow_ne_zero j (Nat.succ_ne_zero _))] at hpow; exact zero_ne_one hpow
    exact (Nat.modEq_of_dvd' hpr.pos (hqb p hpr hpb ▸ ZMod.orderOf_dvd_card_sub_one hNZ)).symm
  have hnode : D∣(A+1)^j := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hm := (hres.mul_left A).add_right 1
    rw [←heq,mul_one] at hm
    exact (hm.pow j).symm.trans (Nat.modEq_zero_iff_dvd.mpr (hlocal D hDm))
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


private theorem root_test {s j : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1) :
    s-1∣2^((s-1+1)^j)-1 := by
  rw [Nat.sub_add_cancel (by omega : 1≤s)]
  exact (Nat.sub_one_dvd_pow_sub_one s j).trans (HaslerPartial.sub_one_dvd_of_divisibility h)

/-- For every positive root and arbitrary power j, a base-two Fermat test
at the radical of s−1 forces its entire prime-power content into one
explicit Mersenne number, independent of s. -/
theorem fermat_root {s j : ℕ} (hs : 1<s) (h : (s^j)^4-1∣2^(s^j)-1)
    (hF : ∀ q : ℕ, q.Prime → q∣s-1 → orderOf (2:ZMod q)∣s-2) :
    s-1∣2^(2^j)-1 := by
  apply saturated (by omega : 0<s-1) (root_test hs h)
  intro d hd
  obtain ⟨q,hq,hqd⟩ := Finset.mem_image.mp hd
  have hqn := Nat.dvd_of_mem_primeFactors hq
  have hds := hqd ▸ hF q (Nat.prime_of_mem_primeFactors hq) hqn
  have hc : 2 ≡ s [MOD d] := Nat.modEq_of_dvd' (by omega) hds
  have hp := root_test hs h
  rw [Nat.sub_add_cancel (by omega : 1≤s)] at hp
  have hk := (order_test q (s^j)).mpr (hqn.trans hp)
  exact Nat.modEq_zero_iff_dvd.mp ((hc.pow j).trans (Nat.modEq_zero_iff_dvd.mpr (hqd ▸ hk)))

private theorem bottom {a : ℕ} (ha : 0<a) (hp : a∣2^((a+1)^2)-1) (hc : ordered a)
    (hr : (periods a).card≤1) : a=1 ∨ a=3 ∨ a=5 := by
  by_cases h : a=1
  · exact Or.inl h
  obtain ⟨A,B,D,hA,_,_,hd,hO,_,_,hrA,_⟩ := descend (by omega : 1<a) hp hc
  have ha1 := rank_zero hA (by omega)
  rw [ha1] at hd
  have hg : a∣15 := (order_test a 4).mp (hO ▸ hd)
  have hh := mem_subproducts [3,5] (by decide) hg
  have hcases : ∀ y∈subproducts [3,5], y=1 ∨ y=3 ∨ y=5 ∨ y=15 := by decide
  rcases hcases _ hh with hh|hh|hh|hh
  · exact Or.inl hh
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr hh)
  · rw [hh] at hr
    have hcard : (periods 15).card=2 := HaslerFourLayers.count 2
    omega

private theorem square_candidates {s : ℕ} (hs : 1<s) (hadm : (s^2)^4-1∣2^(s^2)-1)
    (hc : ordered (s-1)) (hr : (periods (s-1)).card≤2) :
    s-1∣2^16-1 ∨ s-1∣2^36-1 := by
  by_cases hs2 : s-1=1
  · rw [hs2];simp
  obtain ⟨A,B,D,hA,_,_,hd,hO,hpA,hcA,hrA,_⟩ := descend (by omega : 1<s-1) (root_test hs hadm) hc
  have ho := bottom hA hpA hcA (by omega)
  rcases ho with ho|ho|ho
  · left; rw [ho] at hd
    exact (order_test _ _).mp (hO ▸ hd.trans (by decide : (1+1)^2∣16))
  · left; rw [ho] at hd
    exact (order_test _ _).mp (hO ▸ hd)
  · right; rw [ho] at hd
    exact (order_test _ _).mp (hO ▸ hd)

private def factors16 : List ℕ := [3,5,17,257]
private def factors36 : List ℕ := [3,3,3,5,7,13,19,37,73,109]

private theorem certify {s : ℕ} (hs : 1<s) (h : (s^2)^4-1∣2^(s^2)-1)
    (hcan : s-1∣2^16-1 ∨ s-1∣2^36-1) :
    s-1=3 ∨ s-1=15 ∨ s-1=255 ∨ s-1=65535 := by
  have hmem : s-1 ∈ subproducts factors16 ++ subproducts factors36 := by
    rcases hcan with h1|h2
    · exact List.mem_append_left _ (mem_subproducts factors16 (by decide) h1)
    · exact List.mem_append_right _ (mem_subproducts factors36 (by decide) h2)
  have C : ∀ z∈(subproducts factors16 ++ subproducts factors36),
      successorTests ((z+1)^2)=true → z=3 ∨ z=15 ∨ z=255 ∨ z=65535 := by decide +kernel
  have hk : 1<s^2 := one_lt_pow₀ hs (by decide)
  have h4 := HaslerPartial.four_dvd_of_divisibility hk h
  have ht := (HaslerOrderInterface.admissible_iff_three_orders hk ((by decide : 2∣4).trans h4)).mp h
  apply C _ hmem
  rw [Nat.sub_add_cancel (by omega : 1≤s)]
  simp only [successorTests,Bool.and_eq_true,beq_iff_eq]
  exact ⟨passed (by omega) ((order_test _ _).mp ht.2.1),
    passed (by have h0 : 0<(s^2)^2 := pow_pos (by omega) 2; omega) ((order_test _ _).mp ht.2.2)⟩

/-- Among all Hasler squares s² whose root predecessor has at most two
comparable local prime-modulus orders, the only values are 16 and 256. -/
theorem square_two_orders {s : ℕ} (hs : 1<s) (h : (s^2)^4-1∣2^(s^2)-1)
    (hc : ordered (s-1)) (hr : (periods (s-1)).card≤2) : s=4 ∨ s=16 := by
  rcases certify hs h (square_candidates hs h hc hr) with h|h|h|h
  · omega
  · omega
  · have hh : (periods 255).card=3 := HaslerFourLayers.count 3
    rw [h] at hr;omega
  · have hh : (periods 65535).card=4 := HaslerFourLayers.count 4
    rw [h] at hr;omega


/-- If all local orders at the root predecessor pass its own base-two
Fermat test, the only square solution is sixteen,
without assumptions about the number or comparability of the orders. -/
theorem square_fermat_root {s : ℕ} (hs : 1<s) (h : (s^2)^4-1∣2^(s^2)-1)
    (hF : ∀ q : ℕ,q.Prime → q∣s-1 → orderOf (2:ZMod q)∣s-2) : s=4 := by
  have hg : s-1∣15 := fermat_root hs h hF
  have hle := Nat.le_of_dvd (by decide : 0<15) hg
  have hs16 : s≠16 := by
    rintro rfl
    have hf := (order_test 5 (16-2)).mp (hF 5 (by decide) (by decide))
    exact (by decide : ¬5∣2^(16-2)-1) hf
  rcases certify hs h (Or.inl (hg.trans (by decide : 15∣2^16-1))) with hc|hc|hc|hc <;> omega


/-- Korselt's congruence at the root predecessor suffices even without
the squarefreeness condition in the Carmichael criterion. -/
theorem square_korselt {s : ℕ} (hs : 1<s) (h : (s^2)^4-1∣2^(s^2)-1)
    (hk : ∀ q : ℕ, q.Prime → q∣s-1 → q-1∣s-2) : s=4 := by
  apply square_fermat_root hs h
  intro q hq hqn
  let : Fact q.Prime := ⟨hq⟩
  have hpred := hqn.trans (root_test hs h)
  have he := orderOf_dvd_iff_pow_eq_one.mp ((order_test _ _).mpr hpred)
  have hne : (2:ZMod q)≠0 := by
    intro hh
    rw [hh,zero_pow (pow_ne_zero _ (Nat.succ_ne_zero _))] at he
    exact zero_ne_one he
  exact (ZMod.orderOf_dvd_card_sub_one hne).trans (hk q hq hqn)

/-- If s−1 is a prime power, the sole possible Hasler square s² is 16. -/
theorem prime_power_root {s q a : ℕ} (hs : 1<s) (hq : q.Prime) (he : s-1=q^a)
    (h : (s^2)^4-1∣2^(s^2)-1) : s=4 := by
  apply square_korselt hs h
  intro p hp hpd
  rw [he] at hpd
  have hpeq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpd)
  rw [hpeq,show s-2=(s-1)-1 by omega,he]
  exact Nat.sub_one_dvd_pow_sub_one _ _

#print axioms square_korselt
#print axioms prime_power_root

/-- Iterate the rank descent for any fixed exponent. -/
def bound (j : ℕ) : ℕ → ℕ
  | 0 => 2
  | r+1 => 2^((bound j r)^j)

theorem finite_root {n j r : ℕ} (hn : 0<n) (hp : n∣2^((n+1)^j)-1)
    (hc : ordered n) (hr : (periods n).card≤r) : n+1≤bound j r := by
  induction r generalizing n with
  | zero => rw [rank_zero hn hr];rfl
  | succ r ih =>
    by_cases h : n=1
    · rw [h]
      have hlo (l : ℕ) : 0<bound j l := by cases l with
        | zero => exact (by decide : 0<2)
        | succ l => exact pow_pos (by decide) _
      exact one_lt_pow₀ (by decide : 1<2) (pow_ne_zero _ (hlo r).ne')
    obtain ⟨A,_,D,hA,_,_,hd,hord,hpA,hcA,hrA,_⟩ := descend (by omega : 1<n) hp hc
    have hAle := ih hA hpA hcA (by omega)
    have hD := Nat.le_of_dvd (pow_pos (Nat.succ_pos A) j) hd
    have hDp := Nat.pos_of_dvd_of_pos hd (pow_pos (Nat.succ_pos A) j)
    have hdiv := (order_test n D).mp (hord ▸ dvd_refl _)
    have hl := Nat.le_of_dvd (by have hh := one_lt_pow₀ (by decide : 1<2) hDp.ne'; omega : 0<2^D-1) hdiv
    exact (show n+1≤(2:ℕ)^D by omega).trans (Nat.pow_le_pow_right (by decide)
      (hD.trans (Nat.pow_le_pow_left hAle j)))

#print axioms square_fermat_root
#print axioms finite_root

#print axioms descend
#print axioms fermat_root
#print axioms square_two_orders
end HaslerH1RootDescent
