import HaslerTwoSuccessorWitness
import HaslerSingleTop
import Mathlib.NumberTheory.Fermat

namespace HaslerTopWitnessSize

open private order_test from HaslerOrderInterface

private theorem growth {t : ℕ} (ht : 5 ≤ t) : t+2 ≤ 2^(t-2) := by
  have grow (z : ℕ) : z+7 ≤ 2^(z+3) := by
    induction z with
    | zero => decide
    | succ z ih =>
      rw [show z.succ+3=z+3+1 by omega,pow_succ]
      omega
  simpa only [show t-5+7=t+2 by omega,show t-5+3=t-2 by omega] using grow (t-5)

private theorem lower_layers {i t s : ℕ} (ht : 5 ≤ t) (hi : i ≤ t-2)
    (hs : s ∣ Nat.fermatNumber i) :
    (2*2^t+1)*s ≤ Nat.fermatNumber (t-1) := by
  let D := 2^t
  let Y := 2^(2^(t-2))
  have hsmall : s ≤ Y+1 := (Nat.le_of_dvd
    (lt_trans (by decide : 0 < 2) (Nat.two_lt_fermatNumber i)) hs).trans
    (Nat.fermatNumber_mono hi)
  have hY : 2*D+2 ≤ Y := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (growth ht)
    rw [pow_add] at h
    change D*4 ≤ Y at h
    have hd : 0 < D := pow_pos (by decide) _
    omega
  have hF : Nat.fermatNumber (t-1)=Y^2+1 := by
    change 2^(2^(t-1))+1=(2^(2^(t-2)))^2+1
    rw [←pow_mul,←pow_succ,show t-2+1=t-1 by omega]
  rw [hF]
  change (2*D+1)*s ≤ Y^2+1
  calc
    _ ≤ (Y-1)*(Y+1) := Nat.mul_le_mul (by omega) hsmall
    _ ≤ Y^2+1 := by
      have hh : Y-1+1=Y := by omega
      generalize Y-1=z at hh ⊢
      rw [←hh]
      nlinarith

private theorem proper_top {t s : ℕ} (ht : 5 ≤ t)
    (hs : s ∣ Nat.fermatNumber (t-1)) (hne : s ≠ Nat.fermatNumber (t-1)) :
    (2*2^t+1)*s ≤ Nat.fermatNumber (t-1) := by
  obtain ⟨c,hc⟩ := hs
  have hcn : c ≠ 1 := fun h ↦ hne (by simpa only [h,mul_one] using hc.symm)
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hcn
  have hlf : l ∣ Nat.fermatNumber (t-1) := hc ▸ hld.trans (dvd_mul_left _ _)
  obtain ⟨a,ha⟩ := Nat.fermat_primeFactors_one_lt (t-1) l (by omega) hl hlf
  rw [show t-1+2=t+1 by omega,pow_succ, mul_comm (2^t) 2] at ha
  have hapos : 0 < a := by
    by_contra! h
    exact hl.ne_one (by simpa only [show a=0 by omega,zero_mul,zero_add] using ha)
  have hle := Nat.le_mul_of_pos_left (2*2^t) hapos
  have hcp : 0 < c := by
    by_contra! h
    have hf := Nat.two_lt_fermatNumber (t-1)
    rw [hc,show c=0 by omega,mul_zero] at hf
    omega
  have hlc := Nat.le_of_dvd hcp hld
  rw [hc,mul_comm s c]
  exact Nat.mul_le_mul_right s (by omega)

private theorem cofactor_congruence {k t p A : ℕ} (ht : 5 ≤ t) (hk : k=2^t*p)
    (hpos : 0 < k) (hfa : k-1=Nat.fermatNumber (t-1)*A) : 2^t ∣ A+1 := by
  have ht' : t ≤ 2^(t-1) := (show t ≤ t+2 by omega).trans
    ((growth ht).trans (Nat.pow_le_pow_right (by decide) (by omega : t-2 ≤ t-1)))
  have hF : Nat.fermatNumber (t-1) ≡ 1 [MOD 2^t] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 ht')).add_right 1
    simpa only [Nat.fermatNumber,zero_add] using h
  have hmk : Nat.fermatNumber (t-1)*A+1=k := by rw [←hfa]; omega
  have hh : Nat.fermatNumber (t-1)*A+1 ≡ 0 [MOD 2^t] := by
    rw [hmk,hk]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  exact Nat.modEq_zero_iff_dvd.mp (by simpa only [one_mul] using
    ((hF.symm.mul_right A).add_right 1).trans hh)

/-- Every predecessor prime, except the entire top Fermat number when prime,
    is smaller by a factor exceeding twice the dyadic part minus two. -/
theorem predecessor_size {k t p s : ℕ} (ht : 5 ≤ t) (hk : k=2^t*p) (hpos : 0 < k)
    (hF : Nat.fermatNumber (t-1) ∣ k-1) (hpre : k-1 ∣ 2^(2^t)-1)
    (hs : s.Prime) (hsd : s ∣ k-1) :
    s=Nat.fermatNumber (t-1) ∨ (2*2^t-2)*s < p := by
  by_cases heq : s=Nat.fermatNumber (t-1)
  · exact Or.inl heq
  right
  have hh : s ∣ ∏ i∈Finset.range t, Nat.fermatNumber i := by
    rw [Nat.prod_fermatNumber,Nat.fermatNumber]
    simpa only [show 2^(2^t)+1-2=2^(2^t)-1 by omega] using hsd.trans hpre
  obtain ⟨i,hi,hsi⟩ := (hs.prime.dvd_finsetProd_iff _).mp hh
  have hit := Finset.mem_range.mp hi
  have hsep : (2*2^t+1)*s ≤ Nat.fermatNumber (t-1) := by
    by_cases htop : i=t-1
    · exact proper_top ht (htop ▸ hsi) heq
    · exact lower_layers ht (by omega : i ≤ t-2) hsi
  obtain ⟨A,hfa⟩ := hF
  have hA := Nat.le_of_dvd (Nat.succ_pos A) (cofactor_congruence ht hk hpos hfa)
  let D := 2^t
  have hle : (D-1)*((2*D+1)*s) ≤ A*Nat.fermatNumber (t-1) :=
    Nat.mul_le_mul (by change 2^t-1 ≤ A;omega) hsep
  apply Nat.lt_of_mul_lt_mul_left (a:=D)
  calc
    D*((2*D-2)*s) ≤ (D-1)*((2*D+1)*s) := by
      rw [show 2*D-2=2*(D-1) by omega]
      nlinarith only [Nat.zero_le ((D-1)*s)]
    _ ≤ _ := hle
    _ < D*p := by rw [mul_comm A,←hfa,←hk];omega

/-- A predecessor prime at least as large as the odd cofactor forces the
    smallest possible lower block and a power-of-two index t. -/
theorem exceptional_index {k t p s : ℕ} (ht : 5 ≤ t) (hp : Odd p) (hk : k=2^t*p)
    (hF : Nat.fermatNumber (t-1) ∣ k-1) (hpre : k-1 ∣ 2^(2^t)-1)
    (hs : s.Prime) (hsd : s ∣ k-1) (hlarge : p ≤ s) :
    s=Nat.fermatNumber (t-1) ∧ k-1=(2^t-1)*s ∧ ∃ I, t=2^I := by
  have hd : 2 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ t)
  have hpos : 0 < k := hk ▸ Nat.mul_pos (pow_pos (by decide) _) hp.pos
  have htop := (predecessor_size ht hk hpos hF hpre hs hsd).resolve_right (by
    intro H
    have hc : 0 < 2*2^t-2 := by omega
    have hle := Nat.le_mul_of_pos_left s hc
    omega)
  obtain ⟨A,hfa⟩ := hF
  obtain ⟨b,hb⟩ := cofactor_congruence ht hk hpos hfa
  have hA : A=2^t-1 := by
    by_contra h
    have hbp : 0 < b := by
      by_contra! hh
      rw [show b=0 by omega,mul_zero] at hb
      omega
    have hb2 : 2 ≤ b := by
      by_contra! hh
      rw [show b=1 by omega,mul_one] at hb
      omega
    have hdA : 2^t ≤ A := by
      have HH := Nat.mul_le_mul_left (2^t) hb2
      omega
    have H := Nat.mul_le_mul hlarge hdA
    rw [htop,←hfa,mul_comm p,←hk] at H
    omega
  have hshape : k-1=(2^t-1)*s := by rw [hfa,hA,htop,mul_comm]
  exact ⟨htop,hshape,(HaslerSingleTop.prefix_width ht hp hk hpre (htop ▸ hshape)).2⟩

/-- The same escaping prime can be chosen with the predecessor order and the
    size alternative. -/
theorem maximal_h2 {k t p : ℕ} (ht : 5 ≤ t) (hp : p.Prime) (hodd : p ≠ 2)
    (hk : k=2^t*p) (hF : Nat.fermatNumber (t-1) ∣ k-1)
    (hd : orderOf (2:ZMod (k-1))=2^t) (ha : k^4-1 ∣ 2^k-1) :
    ∃ s j : ℕ, s.Prime ∧ s ∣ k-1 ∧ 0 < j ∧ j ≤ t ∧ orderOf (2:ZMod s)=2^j ∧
      (s=Nat.fermatNumber (t-1) ∨ (2*2^t-2)*s < p) ∧ ∀ u : ℕ,
        ¬ s^((k-1).factorization s*(2*2^t*2^t)) ≡ 2^u [MOD (k+1)*(k^2+1)] := by
  obtain ⟨s,hs,hsd,hw⟩ := HaslerTwoSuccessorRank.maximal_h2_witness ht hp hodd hk hF ha
  have hpre := (order_test (k-1) (2^t)).mp (hd ▸ dvd_refl _)
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((order_test s (2^t)).mpr (hsd.trans hpre))
  have hjp : 0 < j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at he
    have hh := (order_test s 1).mp (by rw [he])
    exact hs.not_dvd_one (by simpa using hh)
  exact ⟨s,j,hs,hsd,hjp,hj,he,predecessor_size ht hk
    (hk ▸ Nat.mul_pos (pow_pos (by decide) _) hp.pos) hF hpre hs hsd,hw⟩

end HaslerTopWitnessSize

#print axioms HaslerTopWitnessSize.predecessor_size
#print axioms HaslerTopWitnessSize.exceptional_index
#print axioms HaslerTopWitnessSize.maximal_h2
