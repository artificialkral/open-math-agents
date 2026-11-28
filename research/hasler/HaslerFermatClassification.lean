import HaslerFermatSuccessor
import HaslerShiftedFermat
import HaslerRemainingH2

namespace HaslerFermatClassification

/-- A whole family of omitted Fermat factors is incompatible with the
quadratic successor. The criterion compares only the dyadic parts of two indices. -/
theorem omitted_layer {k t u : ℕ} (hk : 1 < k) (ht : 0 < t) (hu : 3 ≤ u)
    (hc : 2^(2^t)-1 = (k-1)*(2^(2^u)+1))
    (hval : (u+1).factorization 2 < t.factorization 2) :
    ¬ orderOf (2 : ZMod (k^2+1)) ∣ k := by
  obtain ⟨j,m,ho,hj⟩ := Nat.exists_eq_two_pow_mul_odd (n := u+1) (by omega)
  have hv : (u+1).factorization 2 = j := by
    rw [hj,Nat.factorization_mul (by positivity) ho.pos.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat,Nat.add_zero]
  have hd : 2^(j+1) ∣ t := (pow_dvd_pow 2 (by omega : j+1 ≤ t.factorization 2)).trans
    (Nat.ordProj_dvd t 2)
  obtain ⟨h,hh⟩ := ho
  rcases j with _ | _ | j
  · simp only [pow_zero,one_mul] at hj
    exact HaslerFermatSuccessor.low_index hk ht hu hc (Or.inl ⟨by omega,hd⟩)
  · change u+1 = 2*m at hj
    exact HaslerFermatSuccessor.low_index hk ht hu hc (Or.inr ⟨by omega,hd⟩)
  · exact HaslerShiftedFermat.excluded hk ht (e := 2^(j+2)) (j := j+2) rfl
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : 2 ≤ j+2))
      (by simpa only [hh] using hj) (by simpa only [pow_succ' 2 (j+2)] using hd) rfl hc

open private order_test from HaslerOrderInterface
open private fermat_order from HaslerFermatBoundary

set_option exponentiation.threshold 4096 in
/-- Every diagonal complement fails the quadratic successor test.
No predecessor-order, linear-successor, or divisibility-of-k hypothesis enters. -/
theorem least_complement {k t : ℕ} (hk : 1 < k)
    (hc : 2^(2^t)-1 = (k-1)*(2^t+1)) :
    ¬ orderOf (2 : ZMod (k^2+1)) ∣ k := by
  by_cases ht : t < 5
  · intro hs
    have h := (order_test _ _).mp hs
    have hk' : k = 2 ∨ k = 4 ∨ k = 3856 := by
      interval_cases t <;> norm_num at hc <;> omega
    rcases hk' with rfl | rfl | rfl <;> revert h <;> decide
  have hfactor : 2^t+1 ∣ 2^(2^t)-1 := hc ▸ dvd_mul_left _ _
  have hord := (order_test _ _).mpr hfactor
  rw [fermat_order (by omega : 0 < t)] at hord
  obtain ⟨u,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_mul_left t 2).trans hord)
  have hu : 3 ≤ u := by
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : u ≤ 2)
    omega
  have hg : ∀ n : ℕ, 2 ≤ n → n+1 < (2:ℕ)^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have hle := Nat.le_of_dvd (by omega : 0 < u+1) (Nat.ordProj_dvd (u+1) 2)
  have hval : (u+1).factorization 2 < u := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    exact lt_of_le_of_lt hle (hg u (by omega))
  have hval' : (u+1).factorization 2 < t.factorization 2 := by
    simpa only [he,Nat.factorization_pow_self Nat.prime_two] using hval
  exact omitted_layer hk (by omega : 0 < t) hu (he ▸ hc) hval'
  
/-- A successful quadratic test at exact valuation t needs at least
three copies of the predecessor period in C-1 in the nontrivial case. -/
theorem cofactor_gap {k t m C : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (hkm : k = 2^t*m) (hm : Odd m) (hC : 2^(2^t)-1 = (k-1)*C)
    (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) : 3*(2^t)+1 ≤ C := by
  obtain ⟨z,hz,_,ho,_⟩ := HaslerRemainingH2.normalized_complement hk (by omega : 0 < t)
    hkm hm (Nat.lt_two_pow_self) hC
  have hh : z ≠ 1 := by
    intro hh
    have he : C = 2^t+1 := by simp [hz,hh,Nat.add_comm]
    exact least_complement hk (he ▸ hC) hs
  obtain ⟨l,hl⟩ := ho
  have hle := Nat.mul_le_mul_left (2^t) (by omega : 3 ≤ z)
  omega

/-- The shape forced on any surviving single Fermat complement is
expressed at the H2 parameters. The exponent v is the exact two-adic
valuation of k, and the diagonal v=t is impossible. -/
theorem pure_complement_survivor {k t v : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (hd : 2^t ∣ k) (hc : 2^(2^t)-1 = (k-1)*(2^v+1))
    (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) :
    ∃ u : ℕ, 3 ≤ u ∧ v = 2^u ∧ k.factorization 2 = v ∧
      t < v ∧ t.factorization 2 ≤ (u+1).factorization 2 := by
  let D := (2:ℕ)^t
  have hDpos : 0 < D := pow_pos (by decide) _
  have hDX : 1 ≤ (2:ℕ)^D := Nat.one_le_pow _ _ (by decide)
  have hkc : k*(2^v+1) = 2^D+2^v := by
    have hp := Nat.sub_add_cancel hk.le
    have hM := Nat.sub_add_cancel hDX
    change 2^D-1 = (k-1)*(2^v+1) at hc
    nlinarith
  have htd : 2^t ∣ 2^v := by
    have hL : 2^t ∣ 2^D + 2^v := hkc ▸ hd.trans (dvd_mul_right _ _)
    exact (Nat.dvd_add_iff_right (pow_dvd_pow 2 (Nat.lt_two_pow_self.le : t ≤ D))).mpr hL
  have htv : t ≤ v := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (Nat.le_of_dvd (by positivity) htd)
  have hv : 0 < v := by omega
  have hfactor : 2^v+1 ∣ 2^D-1 := hc ▸ dvd_mul_left _ _
  have hvo := (order_test _ _).mpr hfactor
  rw [fermat_order hv] at hvo
  obtain ⟨u,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_mul_left v 2).trans hvo)
  have hu : 3 ≤ u := by
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : u ≤ 2)
    omega
  have hvD : v < D := by have := Nat.le_of_dvd hDpos hvo; omega
  have hprod : k*(2^v+1) = 2^v*(2^(D-v)+1) := by
    rw [hkc,Nat.mul_add,←pow_add,Nat.add_sub_of_le hvD.le,Nat.mul_one]
  have odd_succ_pow (n : ℕ) (hn : 0 < n) : ¬ 2 ∣ (2^n+1) := by
    have hdn := dvd_pow_self 2 hn.ne'
    omega
  have hval := congrArg (fun a : ℕ => a.factorization 2) hprod
  simp only [Nat.factorization_mul (by omega : k ≠ 0) (by positivity : (2:ℕ)^v+1 ≠ 0),
    Nat.factorization_mul (by positivity : (2:ℕ)^v ≠ 0) (by positivity : (2:ℕ)^(D-v)+1 ≠ 0),
    Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (odd_succ_pow v hv),
    Nat.factorization_eq_zero_of_not_dvd (odd_succ_pow (D-v) (by omega)),Nat.add_zero] at hval
  refine ⟨u,hu,he,hval,lt_of_le_of_ne htv (fun heq => least_complement hk (heq ▸ hc) hs),?_⟩
  by_contra! hh
  exact omitted_layer hk (by omega : 0 < t) hu (he ▸ hc) hh hs

end HaslerFermatClassification
#print axioms HaslerFermatClassification.omitted_layer
#print axioms HaslerFermatClassification.least_complement
#print axioms HaslerFermatClassification.cofactor_gap

#print axioms HaslerFermatClassification.pure_complement_survivor
