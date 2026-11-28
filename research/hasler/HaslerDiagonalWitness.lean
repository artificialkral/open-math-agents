import HaslerDiagonalCofactor
import HaslerMissingBlocks

namespace HaslerDiagonalWitness
open HaslerMovingDivisor (factor)
open private composite_coprime from HaslerQuadraticGap

/-- Every finite cutoff for primes or their orders can be passed by
arbitrarily high, genuinely rejected nonpowers of maximal predecessor order.
The failing quadratic successor contains an explicit divisor coprime to
the entire target. At each prime of this divisor an odd order prime above
the chosen cutoff is missing from k. -/
theorem escapes (M N H : ℕ) (hM : 0 < M) :
    ∃ I k m b : ℕ, let X := 2^(2^I)
      H < I ∧ H < k ∧ 4 ≤ I ∧ 1 < m ∧ Odd m ∧ m ≡ 1 [MOD M] ∧
      k=X*m ∧ k.factorization 2=2^I ∧ orderOf (2 : ZMod (k-1))=X ∧
      (¬∃ z : ℕ, k=2^z) ∧ (k-1)*(X+1)=2^X-1 ∧
      (∀ v : ℕ, v ∣ k^4-1 →
        (∀ q : ℕ, q.Prime → q ∣ v → q ≤ N ∨ orderOf (2 : ZMod q) ≤ N) → v ∣ 2^k-1) ∧
      1 < factor b ∧ factor b ∣ k^2+1 ∧ (factor b).Coprime (2^k-1) ∧
      (¬k^2+1 ∣ 2^k-1) ∧
      ∀ q : ℕ, q.Prime → q ∣ factor b →
        ∃ p : ℕ, p.Prime ∧ N < p ∧ p < q ∧ Odd p ∧ p ∣ orderOf (2 : ZMod q) ∧
          ¬p ∣ k ∧ ¬q ∣ 2^k-1 := by
  let B := (2^N)^2
  let L := M*B.factorial
  have hL : 0 < L := Nat.mul_pos hM (Nat.factorial_pos B)
  obtain ⟨I,k,m,hhi,hI,hA,hm,ho,hcon,hk,hval,hord,hnp,hsol,hC⟩ :=
    HaslerDiagonalCofactor.construction L H (N+2) hL
  let X := 2^(2^I)
  have hX : 1 < X := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (pow_ne_zero I (by decide))
  have hs : X ≤ k := hk ▸ Nat.le_mul_of_pos_right _ hm.le
  have hk1 := hX.trans_le hs
  have hlarge := hhi.trans_le ((I.lt_two_pow_self.trans (2^I).lt_two_pow_self).le.trans hs)
  have hXk : X ∣ k := hk ▸ dvd_mul_right _ _
  have he := (dvd_pow_self 2 (pow_ne_zero I (by decide : (2:ℕ)≠0))).trans hXk
  have htest (d : ℕ) (hd : d ≤ B) (hdk : d ∣ k^4-1) : d ∣ 2^k-1 := by
    have hdpos := Nat.pos_of_dvd_of_pos hdk (Nat.sub_pos_of_lt (one_lt_pow₀ hk1 (by decide : (4:ℕ)≠0)))
    have hdL : d ∣ L := (Nat.dvd_factorial hdpos hd).trans (dvd_mul_left _ _)
    have hmod : k ≡ X [MOD d] := by rw [hk]; simpa using (hcon.of_dvd hdL).mul_left X
    have hh := (hmod.pow 4).sub_right (Nat.one_le_pow _ _ hk1.le) (Nat.one_le_pow _ _ hX.le)
    exact ((Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdk))).trans hsol).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 hXk)
  have h4d : 4 ∣ I+1 := (pow_dvd_pow 2 (by omega : 2 ≤ N+2)).trans hA
  let j := (I+1).factorization 2
  have hjd : 2^j ∣ I+1 := Nat.ordProj_dvd _ _
  have hjN : N+2 ≤ j := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero I)).mp hA
  have hjI : j < I := by
    by_contra! hh
    have hle := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans (Nat.le_of_dvd (Nat.succ_pos I) hjd)
    have hp := (I-1).lt_two_pow_self
    have heq : 2^(I-1)*2=2^I := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ I)]
    omega
  obtain ⟨b,_,hF,hFq,hcop,hprime⟩ := HaslerMissingBlocks.omitted_blocks
    (k:=k) (I:=I) (t:=2^I) hk1 (by omega) (by omega) (by positivity)
    (pow_dvd_pow 2 (by change 1+j ≤ I;omega)) ∅ (fun _ ↦ 0) (fun _ ↦ 0)
    (by simp) (by simp) (by simpa using hC.symm)
  refine ⟨I,k,m,b,hhi,hlarge,hI,hm,ho,hcon.of_dvd (dvd_mul_right M _),hk,hval,hord,hnp,hC,
    fun v hv hvv ↦ HaslerPrimeOrderSieve.smooth_of_tests hk1.le he (composite_coprime hk1) htest hv hvv,
    hF,hFq,hcop,?_,?_⟩
  · intro h
    have hone := Nat.gcd_eq_left (hFq.trans h)
    exact hF.ne' (hone.symm.trans hcop.gcd_eq_one)
  · intro q hq hqF
    obtain ⟨p,hp,hpbig,hpq,hpo,hpd,hpk,hqk⟩ := hprime q hq hqF
    have hh := (j+1).lt_two_pow_self
    change 2^(j+1) < p at hpbig
    exact ⟨p,hp,by omega,hpq,hpo,hpd,hpk,hqk⟩

end HaslerDiagonalWitness
#print axioms HaslerDiagonalWitness.escapes
