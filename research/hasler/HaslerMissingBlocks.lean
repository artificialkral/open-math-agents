import HaslerMovingDivisor
import HaslerAurifeuilleIndex

namespace HaslerMissingBlocks
open HaslerMovingDivisor (factor)
open private order_test from HaslerOrderInterface
open private fermat_factor_residue from HaslerLayerDescent

/-- Every prime of the moving divisor detects a missing odd order prime.
The lower bound grows with the dyadic part of the layer index plus one. -/
theorem missing_prime {k b j q : ℕ} (hb : 0 < b) (h4 : 4 ∣ b)
    (hL : 2*b+1 = 2^(2^j)+1) (hc : k.Coprime (2*b+1))
    (hq : q.Prime) (hqF : q ∣ factor b) :
    ∃ p : ℕ, p.Prime ∧ 2^(j+1) < p ∧ p < q ∧ Odd p ∧
      p ∣ orderOf (2 : ZMod q) ∧ ¬p ∣ k ∧ ¬q ∣ 2^k-1 := by
  obtain ⟨_,hsep,hper⟩ := HaslerMovingDivisor.arithmetic hb h4
  let d := orderOf (2 : ZMod q)
  have hd : d ∣ 4*(2*b+1) := (order_test q _).mpr (hqF.trans hper)
  have hshort : ¬d ∣ 4 := fun h ↦ hq.not_dvd_one
    (hsep.gcd_eq_one ▸ Nat.dvd_gcd hqF ((order_test q 4).mp h))
  obtain ⟨a,c,ha,hh,heq⟩ := dvd_mul.mp hd
  have hc1 : c ≠ 1 := by
    intro hc1
    apply hshort
    simpa [heq,hc1] using ha
  obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hc1
  have hpL := hpc.trans hh
  have hpd : p ∣ d := heq ▸ hpc.trans (dvd_mul_left c a)
  have hsize := (Nat.modEq_iff_dvd' hp.pos).mp (fermat_factor_residue (hL ▸ hpL)).symm
  have hbd := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) hsize
  have hodd := hp.odd_of_ne_two (fun h ↦ (show ¬2 ∣ 2*b+1 by omega) (h ▸ hpL))
  let : Fact q.Prime := ⟨hq⟩
  have hq2 : ¬q ∣ 2 := by
    intro h
    have hqeq := Nat.prime_dvd_prime_iff_eq hq Nat.prime_two |>.mp h
    rw [hqeq] at hqF
    have hoddF : factor b % 2 = 1 := by simp [factor,Nat.add_mod,Nat.mul_mod]
    exact (by omega : factor b % 2 ≠ 0) (Nat.mod_eq_zero_of_dvd hqF)
  have hdq : d ∣ q-1 := ZMod.orderOf_dvd_card_sub_one (fun h ↦
    hq2 ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  have hlt := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) (hpd.trans hdq)
  have hpk : ¬p ∣ k := fun h ↦ hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h hpL)
  exact ⟨p,hp,by omega,by omega,hodd,hpd,hpk,fun h ↦ hpk (hpd.trans ((order_test q k).mpr h))⟩

/-- Product of the omitted Fermat numbers on one interval. -/
def block (w n : ℕ) := ∏ a ∈ Finset.range (w+n) \ Finset.range w, ((2:ℕ)^(2^a)+1)

/-- A distinguished omitted layer together with any number of omitted
intervals of neutral length forces the entire displayed divisor into k²+1.
Every prime of that divisor fails the quadratic successor test. -/
theorem omitted_blocks {k I t : ℕ} (hk : 1 < k) (hI : 3 ≤ I) (hI4 : I%4=3)
    (ht : 0 < t) (htd : 2^(1+(I+1).factorization 2) ∣ t)
    (S : Finset ℕ) (w n : ℕ → ℕ) (hw : ∀ a∈S, I ≤ w a)
    (hn : ∀ a∈S, 2^(1+(I+1).factorization 2) ∣ n a)
    (hC : 2^(2^t)-1=(k-1)*((2^(2^I)+1)*∏ a∈S,block (w a) (n a))) :
    ∃ b : ℕ, 2*b=2^(2^((I+1).factorization 2)) ∧ 1 < factor b ∧
      factor b ∣ k^2+1 ∧ (factor b).Coprime (2^k-1) ∧
      ∀ q : ℕ, q.Prime → q ∣ factor b →
        ∃ p : ℕ, p.Prime ∧ 2^((I+1).factorization 2+1) < p ∧ p < q ∧
          Odd p ∧ p ∣ orderOf (2 : ZMod q) ∧ ¬p ∣ k ∧ ¬q ∣ 2^k-1 := by
  obtain ⟨e,b,L,he4,h4,hb,hbE,hL,hstep,hres,hperiod,j,m,hE,hm,hi⟩ :=
    HaslerAurifeuilleIndex.select_parameters hI hI4
  have hj : (I+1).factorization 2=j := by
    rw [hi,hE,Nat.factorization_mul (by positivity) hm.pos.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat,Nat.add_zero]
  have hg : 2^(1+(I+1).factorization 2)=2*e := by rw [hj,pow_add,pow_one,←hE]
  rw [hg] at htd hn
  let C := (2^(2^I)+1)*∏ a∈S,block (w a) (n a)
  have hLodd : (2:ℕ).Coprime L := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hf {v : ℕ} (hv : I ≤ v) : (2^(2^v)+1).Coprime L := by
    have hh : 2^(2^v)+1 ≡ 2 [MOD L] := (hperiod (2^v) (hstep.trans (pow_dvd_pow 2 hv))).add_right 1
    exact hh.gcd_eq.trans hLodd.gcd_eq_one
  have hcop : L.Coprime C := by
    apply (hf (le_refl I)).symm.mul_right
    apply Nat.coprime_prod_right_iff.mpr
    intro a ha
    apply Nat.coprime_prod_right_iff.mpr
    intro v hv
    have hvw := Nat.le_of_not_gt (fun h ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_range.mpr h))
    exact (hf ((hw a ha).trans hvw)).symm
  have ht2 := Nat.le_of_dvd ht htd
  have hpow : 2*e ∣ 2^t := by
    rw [hE,←pow_succ']
    have := j.lt_two_pow_self
    exact pow_dvd_pow 2 (by omega)
  have hLall := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp
    (hperiod (2^t) hpow).symm
  rw [hC] at hLall
  have hLpre := hcop.dvd_mul_right.mp hLall
  have hkc : k.Coprime L := (Nat.modEq_of_dvd' hk.le hLpre).symm.gcd_eq.trans (Nat.gcd_one_left L)
  have hDL : 2^t+2*b ≡ 0 [MOD L] :=
    ((hperiod t htd).add_right (2*b)).trans (Nat.modEq_zero_iff_dvd.mpr (by rw [add_comm,←hL]))
  have hz : 2^t+2*b ≡ 0 [MOD 4*L] := (Nat.modEq_and_modEq_iff_modEq_mul (hLodd.pow_left 2)).mp
    ⟨Nat.modEq_zero_iff_dvd.mpr (dvd_add (pow_dvd_pow 2 (by omega : 2 ≤ t)) (h4.trans (dvd_mul_left _ _))),hDL⟩
  have hperF := orderOf_dvd_iff_pow_eq_one.mp ((order_test (factor b) _).mpr (HaslerMovingDivisor.arithmetic hb h4).2.2)
  have hF : 2^(2^I)+1 ≡ 2^b+1 [MOD factor b] := by
    apply Nat.ModEq.add_right
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact pow_eq_pow_of_modEq (hL ▸ hres) hperF
  have hprod : (∏ a∈S,block (w a) (n a)) ≡ 1 [MOD factor b] := by
    apply Nat.ModEq.prod_one
    intro a ha
    exact HaslerMovingDivisor.neutral_interval (by have := hw a ha; omega) hb h4 (hL ▸ hperiod _ (hn a ha))
  have hCF : C ≡ 2^b+1 [MOD factor b] := by simpa only [C,mul_one] using hF.mul hprod
  refine ⟨b,by rw [hj,←hE,hbE],(HaslerMovingDivisor.arithmetic hb h4).1,
    HaslerMovingDivisor.quadratic hk hb h4 (hL ▸ hz) hC hCF,
    HaslerMovingDivisor.disjoint hb h4 (hL ▸ hkc),?_⟩
  intro q hq hqF
  rw [hj]
  exact missing_prime hb h4 (by rw [hbE,hE]) (hL ▸ hkc) hq hqF

end HaslerMissingBlocks
#print axioms HaslerMissingBlocks.missing_prime
#print axioms HaslerMissingBlocks.omitted_blocks
