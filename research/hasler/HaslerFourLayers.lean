import HaslerLayerSupport

namespace HaslerFourLayers

open HaslerLayerSupport
open private order_test from HaslerOrderInterface
open private core_dvd mem_periods mersenne_chain from HaslerLayerSupport
open private split_mersenne from HaslerLayerDescent

/-- Every Fermat layer occurs in a complete Mersenne predecessor, with
period exactly twice the corresponding power of two. -/
theorem exact_periods (u : ℕ) : periods (2^(2^u)-1) =
    (Finset.range u).image (fun i : ℕ => 2^(i+1)) := by
  let N := 2^(2^u)-1
  have hn : 0<N := by
    have h := one_lt_pow₀ (by decide : 1<(2:ℕ)) (pow_ne_zero u (by decide : (2:ℕ)≠0))
    dsimp [N]; omega
  ext d
  constructor
  · intro hd
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hd
    have hqd : q∣N := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((order_test q (2^u)).mpr hqd)
    have hip : 0 < i := by
      by_contra! hh
      have ho : orderOf (2:ZMod q)∣1 := by rw [he,show i=0 by omega]; simp
      exact (Nat.prime_of_mem_primeFactors hq).not_dvd_one ((order_test q 1).mp ho)
    exact Finset.mem_image.mpr ⟨i-1,Finset.mem_range.mpr (by omega),by simpa [Nat.sub_add_cancel hip] using he.symm⟩
  · intro hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    have hf : 1 < 2^(2^i)+1 := by have := pow_pos (by decide : (0:ℕ)<2) (2^i); omega
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hf.ne'
    have hdiv : 2^(2^i)+1 ∣ 2^(2^(i+1))-1 := split_mersenne i ▸ dvd_mul_left ..
    have hlast := (hqd.trans hdiv).trans (mersenne_chain (Finset.mem_range.mp hi))
    exact HaslerLayerDescent.order_at_fermat_factor hq hqd ▸ mem_periods hn hq hlast

theorem count (u : ℕ) : (periods (2^(2^u)-1)).card=u := by
  have inj : Function.Injective (fun i : ℕ => (2:ℕ)^(i+1)) := fun i j h => by
    exact Nat.succ.inj (Nat.pow_right_injective (by decide : 1<(2:ℕ)) h)
  rw [exact_periods,Finset.card_image_of_injective _ inj,Finset.card_range]

/-- Full Hasler classification under dyadic predecessor order and at most
four distinct orders among its prime factors. -/
theorem classification {k t : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=2^t)
    (hc : (periods (k-1)).card≤4) (h : k^4-1∣2^k-1) :
    k=16 ∨ k=256 ∨ k=65536 := by
  have hdk : 2^t ∣ k := hd ▸ (order_test (k-1) k).mpr (HaslerPartial.sub_one_dvd_of_divisibility h)
  have hp : ∃ a : ℕ, k=2^a := by
    by_cases ht : t≤4
    · exact HaslerPartial.power_two_of_small_period hk h
        (HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order hd ht)
    by_contra hn
    have he := HaslerPartial.even_of_divisibility hk h
    have ho := (HaslerOrderInterface.admissible_iff_three_orders hk (even_iff_two_dvd.mp he)).mp h
    obtain ⟨_,_,_,_,_,_,ht10,_⟩ := HaslerRemainingH2.remaining (by omega) hk hd hdk ho.2.1 ho.2.2 hn
    have h512 : 512∣k := (pow_dvd_pow 2 (by omega : 9≤t)).trans hdk
    have hsmall := core_dvd hk hd hdk h512 hc
    have h8 : 2^t∣2^7 := hd ▸ (order_test (k-1) 128).mpr hsmall
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp h8
    omega
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨n,hn,rfl⟩ := HaslerPartial.classification_of_power_two h
  rw [count] at hc
  interval_cases n <;> decide

end HaslerFourLayers
#print axioms HaslerFourLayers.exact_periods
#print axioms HaslerFourLayers.count
#print axioms HaslerFourLayers.classification