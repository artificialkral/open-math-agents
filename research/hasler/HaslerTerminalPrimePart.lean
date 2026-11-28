import HaslerTerminalOddFactor
import HaslerTerminalSuccessors

namespace HaslerTerminalPrimePart
open HaslerWholeSuccessor (value)
open private interval_identity from HaslerTerminalOddFactor

private theorem exponential {b : ℕ} (hb : 16≤b) : (2*b)^3<2^b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.add_succ,pow_succ 2 (16+j)]
    change (2*(16+j+1))^3<2^(16+j)*2
    have hh : (2*(16+j+1))^3 ≤ 2*(2*(16+j))^3 := by
      nlinarith only [Nat.zero_le j,Nat.zero_le (j^2),Nat.zero_le (j^3)]
    omega

/-- If k=2bp has prime odd cofactor p and contains the full last Fermat
factor at period 2b, the Hasler assumption forces both successors prime.
No condition on the factorization of b is needed. -/
theorem both_prime {b k p : ℕ} (hb : 16≤b) (hp : p.Prime) (ho : p≠2)
    (hk : k=2*b*p) (hF : 2^b+1∣k-1) (h : k^4-1∣2^k-1) :
    (k+1).Prime ∧ (k^2+1).Prime := by
  have hb0 : 0<2*b := by omega
  have hk1 : 1<k := hk ▸ hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hb0)
  have hY : 1<2^b := one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega)
  obtain ⟨A,hA⟩ := hF
  have hA0 : 0<A := by
    by_contra! hh
    rw [show A=0 by omega,mul_zero] at hA
    omega
  have hYk := Nat.le_mul_of_pos_right (2^b+1) hA0
  have hc := exponential hb
  have hpsq : (2*b)^2<p := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_left (2*b) hh
    rw [show (2*b)*(2*b)^2=(2*b)^3 by ring,←hk] at hmul
    omega
  have hsize : 2*b<p := (Nat.le_self_pow (by decide : (2:ℕ)≠0) (2*b)).trans_lt hpsq
  have hklt := Nat.mul_lt_mul_of_pos_right hsize hp.pos
  have hk2lt := Nat.mul_lt_mul_of_pos_right hpsq (pow_pos hp.pos 2)
  have htrim : k<(2*p)^2 := by rw [hk]; nlinarith only [hklt,Nat.zero_le (p^2)]
  have htrim2 : k^2<(4*p)^3 := by rw [hk]; nlinarith only [hk2lt,Nat.zero_le (p^3)]
  have hni := HaslerTerminalSuccessors.neither_internal hY (dvd_pow_self 2 (by omega : b≠0))
    hA0 (show k=A*(2^b+1)+1 by rw [mul_comm,←hA];omega)
  have he : (2^b)^2=(2:ℕ)^(2*b) := by rw [←pow_mul,Nat.mul_comm b 2]
  rw [he] at hni
  have hform : k=(2*b)*p^1 := by simpa using hk
  constructor
  · by_contra hn
    have hh := HaslerPartial.odd_successor_individual_reduction (b:=0) hk1 hp ho hform
      (by simpa using htrim) hn h
    exact hni.1 (by simpa using hh)
  · by_contra hn
    have hh := HaslerPartial.odd_square_successor_individual_reduction (b:=0) hk1 hp ho hform
      (by simpa using htrim2) hn h
    exact hni.2 (by simpa using hh)

/-- For exactly one omitted initial layer the cofactor is the alternating
geometric quotient of index 2^T-1. -/
theorem first_gap {X T k m : ℕ} (hX : 1<X) (hT : 1<T)
    (hk : k=value (Finset.range T \ Finset.range 1) X) (hm : k=X*m) :
    (X+1)*m=X^(2^T-1)+1 := by
  let P := ∏ j∈Finset.range T \ Finset.range 1, (X^(2^j)+1)
  have hi := interval_identity hX.le hT.le
  change (X^2-1)*P=X^(2^T)-1 at hi
  change k=(X-1)*P+1 at hk
  have hf : X^2-1=(X-1)*(X+1) := by
    apply Nat.sub_eq_of_eq_add
    have he := Nat.sub_add_cancel hX.le
    generalize X-1=w at he ⊢
    rw [←he];ring
  have hE := Nat.one_le_pow T 2 (by decide)
  have hpow : X^(2^T-1)*X=X^(2^T) := by rw [←pow_succ,Nat.sub_add_cancel hE]
  have hP : (X-1)*(X+1)*P+1=X^(2^T) := by
    rw [←hf,hi,Nat.sub_add_cancel (Nat.one_le_pow _ X hX.le)]
  apply Nat.eq_of_mul_eq_mul_left hX.le
  calc
    X*((X+1)*m) = k*(X+1) := by rw [hm]; ring
    _ = X^(2^T)+X := by rw [hk,←hP]; ring
    _ = X*(X^(2^T-1)+1) := by rw [←hpow]; ring

/-- A prime cofactor in the first-gap case forces a Mersenne prime index. -/
theorem mersenne_of_first_prime {X T k m : ℕ} (hX : 1<X) (hT : 1<T)
    (hk : k=value (Finset.range T \ Finset.range 1) X) (hm : k=X*m) (hp : m.Prime) :
    Nat.Prime (2^T-1) := by
  let U := 2^T-1
  have he := dvd_pow_self 2 hT.ne_zero
  have hlt := Nat.pow_le_pow_right (by decide : 0<2) hT
  have hu : 1<U := by dsimp [U];omega
  have ho : Odd U := by apply Nat.odd_iff.mpr; dsimp [U];omega
  obtain ⟨q,hq,hqU⟩ := Nat.exists_prime_and_dvd hu.ne'
  by_contra hn
  change ¬U.Prime at hn
  have hqne : q≠U := fun h ↦ hn (h ▸ hq)
  have hqsmall := lt_of_le_of_ne (Nat.le_of_dvd hu.le hqU) hqne
  have hqo : Odd q := by
    obtain ⟨r,hr⟩ := hqU
    exact (Nat.odd_mul.mp (hr ▸ ho)).1
  let C := (X^q+1)/(X+1)
  have hC : (X+1)*C=X^q+1 := Nat.mul_div_cancel' (by
    simpa using hqo.nat_add_dvd_pow_add_pow (x:=X) (y:=1))
  have hCm := HaslerTerminalOddFactor.alternating_factor hX (by decide : 0<1) hT hqo
    (by simp) hqU hk hm
  have hmp := first_gap hX hT hk hm
  have hxq : X<X^q := by simpa using Nat.pow_lt_pow_right hX hq.one_lt
  have hxu := Nat.pow_lt_pow_right hX hqsmall
  rcases (Nat.dvd_prime hp).mp hCm with h|h
  · change C=1 at h
    rw [h,mul_one] at hC
    omega
  · change C=m at h
    rw [h,hmp] at hC
    change X^U+1=X^q+1 at hC
    omega

end HaslerTerminalPrimePart
#print axioms HaslerTerminalPrimePart.both_prime
#print axioms HaslerTerminalPrimePart.first_gap
#print axioms HaslerTerminalPrimePart.mersenne_of_first_prime
