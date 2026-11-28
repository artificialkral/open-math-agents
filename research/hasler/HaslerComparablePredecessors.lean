import HaslerChain

namespace HaslerComparablePredecessors

open HaslerLayerSupport HaslerLayerDescent HaslerChain
open private order_test from HaslerOrderInterface
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- A bounded-length divisibility chain implies an explicit finite interval,
even when the local orders contain multiple different odd primes. -/
theorem finite_interval {n r : ℕ} (hn : 0<n) (hp : n∣2^(n+1)-1)
    (hc : ordered n) (hr : (periods n).card≤r) : n+1≤tower r := by
  induction r generalizing n with
  | zero =>
    by_contra! hh
    have hbig : 1<n := by change 2<n+1 at hh; omega
    obtain ⟨A,_,_,_,_,_,_,_,_,_,hlt,_⟩ := descend hbig hp hc
    omega
  | succ r ih =>
    by_cases hsmall : n=1
    · subst n
      have hh (s : ℕ) : 2≤tower s := by
        induction s with
        | zero => decide
        | succ j ih => exact (show (2:ℕ)^1≤2^(tower j) from Nat.pow_le_pow_right (by decide) (by omega))
      exact hh (r+1)
    obtain ⟨A,_,D,hA,_,_,hDA,hD,hpA,hcA,hlt,_⟩ := descend (by omega : 1<n) hp hc
    have hAd := ih hA hpA hcA (by omega)
    have hDM : D ≤ tower r := (Nat.le_of_dvd (Nat.succ_pos A) hDA).trans hAd
    have hdiv := (order_test n D).mp (hD ▸ dvd_refl _)
    have hDpos : 0<D := Nat.pos_of_dvd_of_pos hDA (Nat.succ_pos A)
    have hpow : 1<(2:ℕ)^D := one_lt_pow₀ (by decide) hDpos.ne'
    have hle := Nat.le_of_dvd (by omega : 0<2^D-1) hdiv
    exact (show n+1≤2^D by omega).trans (Nat.pow_le_pow_right (by decide) hDM)

set_option exponentiation.threshold 4096
/-- In the only non-dyadic four-order case both factors of the primitive
cyclotomic quotient must be nontrivial, and the valuation of k at 2 is four. -/
theorem non_dyadic_four {k : ℕ} (hk : 1<k) (h : k^4-1∣2^k-1) (hc : ordered (k-1))
    (hr : (periods (k-1)).card≤4) (hn : ¬∃ t : ℕ, orderOf (2:ZMod (k-1))=2^t) :
    ∃ B C : ℕ, 1<B ∧ 1<C ∧ B*C=(2^1928+1)/257 ∧ k=3855*B+1 ∧
      k≡3856 [MOD 7712] ∧ ∀ q : ℕ, q.Prime → q∣B → orderOf (2:ZMod q)=3856 := by
  rcases four_orders hk h hc hr with h16|h256|h65536|⟨_,B,hB,hkB,hdiv,horders⟩
  · apply (hn ⟨2,?_⟩).elim
    rw [h16]
    apply Nat.dvd_antisymm ((order_test 15 4).mpr (by decide))
    have h5 := (order_test 5 _).mpr ((by decide : 5∣15).trans ((order_test 15 _).mp (dvd_refl _)))
    rwa [HaslerLayerDescent.order_at_fermat_factor (t:=1) (by decide : Nat.Prime 5) (by decide)] at h5
  · apply (hn ⟨3,?_⟩).elim
    rw [h256]
    apply Nat.dvd_antisymm ((order_test 255 8).mpr (by decide))
    have hq := (order_test 17 _).mpr ((by decide : 17∣255).trans ((order_test 255 _).mp (dvd_refl _)))
    rwa [HaslerLayerDescent.order_at_fermat_factor (t:=2) (by decide : Nat.Prime 17) (by decide)] at hq
  · apply (hn ⟨4,?_⟩).elim
    rw [h65536]
    apply Nat.dvd_antisymm ((order_test 65535 16).mpr (by decide))
    have hq := (order_test 257 _).mpr ((by decide : 257∣65535).trans ((order_test 65535 _).mp (dvd_refl _)))
    rwa [HaslerLayerDescent.order_at_fermat_factor (t:=3) (by decide : Nat.Prime 257) (by decide)] at hq
  obtain ⟨C,hBC⟩ := hdiv
  have hC : 1<C := by
    by_contra! hh
    interval_cases C
    · simp at hBC
    · have hBeq : B=(2^1928+1)/257 := by simpa using hBC.symm
      have hk7 : k%7=1 ∨ k%7=6 := by rw [hkB,hBeq]; decide
      have h7 : 7∣k^4-1 := by
        have hm : k^4%7=1 := by rw [Nat.pow_mod]; rcases hk7 with hh|hh <;> rw [hh]
        exact (Nat.modEq_iff_dvd' (Nat.one_le_pow 4 k (by omega))).mp (show 1 ≡ k^4 [MOD 7] from hm.symm)
      have h3 := (order_test 7 k).mpr (h7.trans h)
      have hO : orderOf (2:ZMod 7)=3 := orderOf_eq_prime (by decide) (by decide)
      rw [hO,hkB,hBeq] at h3
      exact (by decide +kernel : ¬ 3∣3855*((2^1928+1)/257)+1) h3
  have hres : B ≡ 1 [MOD 7712] := by
    apply modEq_one_of_prime_divisors (by omega : B≠0)
    intro q hq hqd
    have hdo := horders q hq hqd
    have : Fact q.Prime := ⟨hq⟩
    have hp : (2:ZMod q)^3856=1 := orderOf_dvd_iff_pow_eq_one.mp (hdo ▸ dvd_refl _)
    have hNZ : (2:ZMod q)≠0 := by intro hh; simp [hh] at hp
    have hdq : 3856∣q-1 := hdo ▸ ZMod.orderOf_dvd_card_sub_one hNZ
    have hq8 : q%8=1 := by have := (by decide : 8∣3856).trans hdq; have := hq.two_le; omega
    obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff (by omega : q≠2)).mpr (Or.inl hq8)
    have hx0 : x≠0 := by intro hh; exact hNZ (by simpa [hh] using hx)
    have hhalf : (2:ZMod q)^(q/2)=1 := by
      rw [hx,←pow_two,←pow_mul,show 2*(q/2)=q-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx0
    have hh := orderOf_dvd_of_pow_eq_one hhalf
    rw [hdo] at hh
    exact (Nat.modEq_of_dvd' hq.pos (show 7712∣q-1 by omega)).symm
  exact ⟨B,C,hB,hC,hBC.symm,hkB,by rw [hkB]; simpa using (hres.mul_left 3855).add_right 1,horders⟩

end HaslerComparablePredecessors
#print axioms HaslerComparablePredecessors.finite_interval
#print axioms HaslerComparablePredecessors.non_dyadic_four