import HaslerFermatClassification

namespace HaslerIndexLimit

private theorem dyadic {n : ℕ} (h : 0 < n) :
    ∃ m, Odd m ∧ n = 2^(n.factorization 2)*m := by
  obtain ⟨j,m,hm,hj⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'
  have hv : n.factorization 2 = j := by
    rw [hj,Nat.factorization_mul (by positivity) hm.pos.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat,Nat.add_zero]
  exact ⟨m,hm,hv ▸ hj⟩

/-- Exact boundary for a common divisor of the two index expressions.
When the dyadic part of t is too small, there is no L>1 to align. -/
theorem coprime_iff {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    (2^a+1).Coprime (2^t-1) ↔ t.factorization 2 ≤ a.factorization 2 := by
  obtain ⟨m,hm,hA⟩ := dyadic ha
  obtain ⟨n,hn,hT⟩ := dyadic ht
  constructor
  · intro hc
    by_contra! hlt
    let e := 2^(a.factorization 2)
    let L := 2^e+1
    have hL : 1 < L := by dsimp [L]; have := Nat.one_le_pow e 2 (by decide); omega
    have hneg : (2 : ZMod L)^e = -1 := by
      have hh := ZMod.natCast_self L
      conv_lhs at hh => arg 1; change 2^e+1
      push_cast at hh; linear_combination hh
    have haL : L ∣ 2^a+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hA,pow_mul,show (2 : ZMod L)^(2^(a.factorization 2)) = -1 from hneg,hm.neg_one_pow]
      simp
    have htdiv : 2*e ∣ t := (show 2*e ∣ 2^(t.factorization 2) by
      dsimp [e]; rw [←pow_succ']; exact pow_dvd_pow 2 (by omega)).trans (Nat.ordProj_dvd t 2)
    obtain ⟨v,hv⟩ := htdiv
    have htL : L ∣ 2^t-1 := by
      apply (Nat.modEq_iff_dvd' (Nat.one_le_pow t 2 (by decide))).mp
      apply (ZMod.natCast_eq_natCast_iff 1 (2^t) L).mp
      push_cast
      rw [hv,mul_comm 2 e,pow_mul,pow_mul,hneg]
      simp
    exact hL.ne' (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd haL htL))
  · intro hv
    by_contra hh
    obtain ⟨q,hq,hqA,hqT⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have hneg : (2 : ZMod q)^a = -1 := by
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr hqA
      push_cast at z; linear_combination z
    have hone : (2 : ZMod q)^t = 1 := by
      have z := (ZMod.natCast_eq_natCast_iff 1 (2^t) q).mpr
        (Nat.modEq_of_dvd' (Nat.one_le_pow t 2 (by decide)) hqT)
      simpa using z.symm
    have hdiv : 2^(t.factorization 2) ∣ a := (pow_dvd_pow 2 hv).trans (Nat.ordProj_dvd a 2)
    have hperiod : t ∣ a*n := by
      calc t = 2^(t.factorization 2)*n := hT
           _ ∣ a*n := Nat.mul_dvd_mul hdiv (dvd_refl n)
    obtain ⟨v,hv'⟩ := hperiod
    have hbad : (-1 : ZMod q) = 1 := by
      calc
        (-1 : ZMod q) = ((2 : ZMod q)^a)^n := by rw [hneg,hn.neg_one_pow]
        _ = (2 : ZMod q)^(t*v) := by rw [←pow_mul,hv']
        _ = 1 := by rw [pow_mul,hone,one_pow]
    have htwo : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by push_cast; linear_combination -hbad)
    have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp htwo
    subst q
    have h2 := dvd_pow_self 2 ha.ne'
    omega

/-- A shared nontrivial index divisor rules out the whole single-layer
candidate, independently of the predecessor and linear successor tests. -/
theorem single_layer_test {k t u : ℕ} (hk : 1 < k) (ht : 0 < t) (hu : 3 ≤ u)
    (hc : 2^(2^t)-1 = (k-1)*(2^(2^u)+1))
    (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) : (2^(u+1)+1).Coprime (2^t-1) := by
  apply (coprime_iff (by omega : 0 < u+1) ht).mpr
  by_contra! hg
  exact HaslerFermatClassification.omitted_layer hk ht hu hc hg hs

end HaslerIndexLimit
#print axioms HaslerIndexLimit.coprime_iff
#print axioms HaslerIndexLimit.single_layer_test
