import HaslerCofactorResidues

namespace HaslerHalfBlockSuccessor
open HaslerMissingBlocks (block)
open HaslerMovingDivisor (factor)
open private order_test from HaslerOrderInterface
open private interval_identity from HaslerTerminalOddFactor

/-- When the exponent doubling across a block is minus one modulo 2b+1,
the block has value minus the inverse of its initial power of two. -/
theorem half_interval {b w n : ℕ} (hb : 0 < b) (h4 : 4 ∣ b) (hw : 2 ≤ w)
    (hn : 2*b+1 ∣ 2^n+1) :
    (block w n : ZMod (factor b))*(2:ZMod (factor b))^(2^w) = -1 := by
  let F := factor b
  let z := (2:ZMod F)^(2^w)
  let P := block w n
  have hper := (order_test F _).mpr (HaslerMovingDivisor.arithmetic hb h4).2.2
  have hz : z^(2*b+1)=1 := by
    rw [show z^(2*b+1)=(2:ZMod F)^(2^w*(2*b+1)) by simp only [z,pow_mul]]
    exact orderOf_dvd_iff_pow_eq_one.mp (hper.trans (mul_dvd_mul_right (pow_dvd_pow 2 hw) _))
  have hcop := HaslerMovingDivisor.disjoint (k:=2^w) hb h4
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ 2*b+1)).pow_left w)
  have hu : IsUnit (z-1) := by
    simpa only [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)),Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,z]
      using (ZMod.isUnit_iff_coprime (2^(2^w)-1) F).mpr hcop.symm
  have hh := interval_identity (X:=2) (by decide) (Nat.le_add_right w n)
  change (2^(2^w)-1)*P=2^(2^(w+n))-1 at hh
  have he := congrArg (fun v : ℕ ↦ (v:ZMod F)) hh
  push_cast [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide))] at he
  rw [pow_add 2 w n,pow_mul,show (2:ZMod F)^(2^w)=z by rfl] at he
  have hinv : z^(2^n)*z=1 := by
    rw [←pow_succ];exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hz).trans hn)
  change (P:ZMod F)*z= -1
  apply hu.mul_right_inj.mp
  linear_combination z*he+hinv

/-- Two half-period omissions can force the moving factor into the linear
successor. Further omitted factors of product one have no effect. -/
theorem linear_pair {k D I b u v n m T : ℕ} (hk : 1 < k)
    (hb : 0 < b) (h4 : 4 ∣ b) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hI : 2^I ≡ b [MOD 4*(2*b+1)]) (hz : D+2*b ≡ 0 [MOD 4*(2*b+1)])
    (huv : 2^u+2^v+b ≡ 0 [MOD 4*(2*b+1)])
    (hn : 2*b+1 ∣ 2^n+1) (hm : 2*b+1 ∣ 2^m+1) (hT : T ≡ 1 [MOD factor b])
    (hC : 2^D-1=(k-1)*((2^(2^I)+1)*block u n*block v m*T)) :
    factor b ∣ k+1 := by
  let F := factor b
  let z (w : ℕ) := (2:ZMod F)^(2^w)
  let y := (2:ZMod F)^b
  have hper := orderOf_dvd_iff_pow_eq_one.mp ((order_test F _).mpr (HaslerMovingDivisor.arithmetic hb h4).2.2)
  have hi : z I=y := pow_eq_pow_of_modEq hI hper
  have hzuv : z u*z v*y=1 := by
    have hh := pow_eq_pow_of_modEq huv hper
    simpa only [pow_add,pow_zero,z,y] using hh
  have hprod : (block u n:ZMod F)*(block v m:ZMod F)=y := by
    calc
      _ = ((block u n:ZMod F)*(block v m:ZMod F))*(z u*z v*y) := by rw [hzuv,mul_one]
      _ = ((block u n:ZMod F)*z u)*((block v m:ZMod F)*z v)*y := by ring
      _ = y := by rw [half_interval hb h4 hu hn,half_interval hb h4 hv hm];ring
  apply (HaslerCofactorResidues.tests hk hb h4 hz hC (dvd_refl F)).1.mpr
  have ht' : (T:ZMod F)=1 := by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hT
  push_cast
  change (z I+1)*_ * _ * (T:ZMod F) = y*(y+1)
  rw [ht',mul_one,mul_assoc,hprod,hi,mul_comm]

/-- The index choices for the two half-periods include independent
arithmetic progressions of starting indices. -/
theorem phases {I e b : ℕ} (hI : 3 ≤ I) (he : 4 ≤ e) (h4 : 4 ∣ b)
    (hL : 2*b=2^e) (hr : 2^I ≡ b [MOD 4*(2*b+1)])
    (hper : ∀ n : ℕ, 2*e ∣ n → (2:ℕ)^n ≡ 1 [MOD 2*b+1]) (a c : ℕ) :
    let w := fun x : ℕ ↦ I+e-1+(2*e)*x
    2^(w a)+2^(w c)+b ≡ 0 [MOD 4*(2*b+1)] := by
  let L := 2*b+1
  let w := fun x : ℕ ↦ I+e-1+(2*e)*x
  have hbase (x : ℕ) : 2^(w x) ≡ 2^(I+e-1) [MOD L] := by
    dsimp [w];rw [pow_add]
    simpa only [mul_one] using (hper _ (dvd_mul_right (2*e) x)).mul_left (2^(I+e-1))
  have htop : 2^(I+e-1)+2^(I+e-1)=2^I*2^e := by
    rw [←pow_add,←mul_two,←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ I+e)]
  have hterm : b*2^e+b ≡ 0 [MOD L] := Nat.modEq_zero_iff_dvd.mpr
    (show L ∣ b*2^e+b by rw [←hL,show b*(2*b)+b=b*L by dsimp [L];ring]; exact dvd_mul_left _ _)
  have hl := (((hr.of_dvd (dvd_mul_left L 4)).mul_right (2^e)).add_right b).trans hterm
  have hmod := ((hbase a).add (hbase c)).add_right b
  rw [htop] at hmod
  have hfour (x : ℕ) : 4 ∣ 2^(w x) := pow_dvd_pow 2 (by dsimp [w]; omega : 2 ≤ w x)
  have hcop : (4:ℕ).Coprime L :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [L]; omega : ¬2 ∣ L)).pow_left 2
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_add (hfour a) (hfour c)) h4),hmod.trans hl⟩

end HaslerHalfBlockSuccessor
#print axioms HaslerHalfBlockSuccessor.half_interval
#print axioms HaslerHalfBlockSuccessor.linear_pair
#print axioms HaslerHalfBlockSuccessor.phases
