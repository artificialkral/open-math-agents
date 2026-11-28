import HaslerRootSupport

namespace HaslerLargePrimes

/-- For any fixed power and any finite set S, the predecessor of a
sufficiently large admissible root contains two distinct primes outside S.
Taking j = 1 gives the result directly for every Hasler solution. -/
theorem two_outside (S : Finset ℕ) {s j : ℕ} (hs : 2 < s) (hj : 0 < j)
    (h : (s^j)^4-1 ∣ 2^(s^j)-1)
    (hlarge : let B := ∏ p ∈ S, 2^(p-1); B*(2^((B+1)^j)-1)+1 < s) :
    2 ≤ ((s-1).primeFactors \ S).card := by
  let n := s-1
  let T := n.primeFactors \ S
  have hn : 1 < n := by dsimp [n]; omega
  change 2 ≤ T.card
  by_contra! hcard
  obtain ⟨q,hqn,hT⟩ : ∃ q ∈ n.primeFactors, T ⊆ {q} := by
    by_cases ht : T.Nonempty
    · obtain ⟨q,hq⟩ := ht
      refine ⟨q,(Finset.mem_sdiff.mp hq).1,?_⟩
      intro p hp
      exact Finset.mem_singleton.mpr
        ((Finset.card_le_one_iff.mp (by omega : T.card ≤ 1)) hp hq)
    · obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hn.ne'
      exact ⟨q,hq.mem_primeFactors hqd (by omega), fun _ hp => (ht ⟨_,hp⟩).elim⟩
  have hq := Nat.prime_of_mem_primeFactors hqn
  let r := n / q^(n.factorization q)
  have he := (hq.dvd_iff_one_le_factorization (by omega : n ≠ 0)).mp (Nat.dvd_of_mem_primeFactors hqn)
  have hr : s-1 = r*q^(n.factorization q) := by
    simpa only [mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have hsup : r.primeFactors ⊆ S := by
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpn := (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      (hpd.trans (Nat.ordCompl_dvd n q)) (by omega)
    by_contra hns
    have heq : p = q := Finset.mem_singleton.mp (hT (Finset.mem_sdiff.mpr ⟨hpn,hns⟩))
    subst p
    exact Nat.not_dvd_ordCompl hq (by omega : n ≠ 0) hpd
  exact (Nat.not_le_of_lt hlarge) (HaslerRootSupport.bounded_root S (by omega) hj hq he hr hsup h)

end HaslerLargePrimes
#print axioms HaslerLargePrimes.two_outside
