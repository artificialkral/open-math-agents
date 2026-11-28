import HaslerMissingBlocks

namespace HaslerCofactorResidues
open HaslerMovingDivisor (factor)
open private order_test from HaslerOrderInterface

/-- Exact tests at every divisor B of the moving factor, including prime
powers and composite B. They apply to an arbitrary complementary divisor C. -/
theorem tests {k D C b B : ℕ} (hk : 1 < k) (hb : 0 < b) (h4 : 4 ∣ b)
    (hz : D+2*b ≡ 0 [MOD 4*(2*b+1)]) (hC : 2^D-1=(k-1)*C) (hB : B ∣ factor b) :
    let y := (2:ZMod B)^b
    (B ∣ k+1 ↔ (C:ZMod B)=y*(y+1)) ∧
    (B ∣ k^2+1 ↔ ((C:ZMod B)-(y+1))*((C:ZMod B)-(3*y-2))=0) := by
  let y := (2:ZMod B)^b
  let E := (2:ZMod B)^D
  obtain ⟨_,hcop,hper⟩ := HaslerMovingDivisor.arithmetic hb h4
  have h5 : IsUnit (5:ZMod B) := by
    have hh := ((hcop.of_dvd_left hB).of_dvd_right (by decide : 5 ∣ 15)).symm
    simpa using (ZMod.isUnit_iff_coprime 5 B).mpr hh
  have h2 : IsUnit (2:ZMod B) := by
    have hh : ¬2 ∣ factor b := by
      have hf : factor b%2=1 := by simp [factor,Nat.mul_mod,Nat.add_mod]
      omega
    simpa using (ZMod.isUnit_iff_coprime 2 B).mpr
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hh).of_dvd_right hB)
  have hy : 1 < (2:ℕ)^b := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hb.ne'
  have hQ : 2*y^2-2*y+1=0 := by
    have hh := (ZMod.natCast_eq_zero_iff (factor b) B).mpr hB
    dsimp only [factor] at hh
    push_cast [Nat.cast_sub hy.le] at hh
    dsimp only [y];linear_combination hh
  have hperB := orderOf_dvd_iff_pow_eq_one.mp ((order_test B _).mpr (hB.trans hper))
  have hEY : E*y^2=1 := by
    have hh := pow_eq_pow_of_modEq hz hperB
    rw [pow_zero,pow_add,mul_comm 2 b,pow_mul] at hh
    exact hh
  have he : E=2-4*y := by
    have hyu := isUnit_of_mul_isUnit_right (show IsUnit (E*y^2) by rw [hEY]; exact isUnit_one)
    apply hyu.mul_left_inj.mp
    linear_combination hEY+(2*y+1)*hQ
  have hnat : (k-1)*C+1=2^D := hC ▸ Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
  have hkc := congrArg (fun v : ℕ ↦ (v:ZMod B)) hnat
  push_cast [Nat.cast_sub hk.le] at hkc
  change ((k:ZMod B)-1)*C+1=E at hkc
  rw [he] at hkc
  have hc : IsUnit (C:ZMod B) := by
    apply isUnit_of_mul_isUnit_right (x:=((k:ZMod B)-1)*(4*y-3))
    rwa [show ((k:ZMod B)-1)*(4*y-3)*C=5 by linear_combination (4*y-3)*hkc-8*hQ]
  have hx : (k:ZMod B)*C=C+1-4*y := by linear_combination hkc
  have hlin : ((k:ZMod B)+1)*C=2*((C:ZMod B)-y*(y+1)) := by linear_combination hx+hQ
  have hquad : ((k:ZMod B)^2+1)*(C:ZMod B)^2=2*(((C:ZMod B)-(y+1))*((C:ZMod B)-(3*y-2))) := by
    linear_combination ((k:ZMod B)*C+(C+1-4*y))*hx+5*hQ
  constructor
  · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
    change (k:ZMod B)+1=0 ↔ (C:ZMod B)=y*(y+1)
    rw [←hc.mul_left_eq_zero, hlin, h2.mul_right_eq_zero, sub_eq_zero]
  · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    rw [←(hc.pow 2).mul_left_eq_zero,hquad,h2.mul_right_eq_zero]

/-- At a prime of the moving divisor the two roots of the quadratic test
give precisely two congruence classes of the omitted cofactor. -/
theorem prime_tests {k D C b q : ℕ} (hk : 1 < k) (hb : 0 < b) (h4 : 4 ∣ b)
    (hz : D+2*b ≡ 0 [MOD 4*(2*b+1)]) (hC : 2^D-1=(k-1)*C)
    (hq : q.Prime) (hF : q ∣ factor b) :
    (q ∣ k+1 ↔ C ≡ 2^b*(2^b+1) [MOD q]) ∧
    (q ∣ k^2+1 ↔ C ≡ 2^b+1 [MOD q] ∨ C+2 ≡ 3*2^b [MOD q]) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨h1,h2⟩ := tests hk hb h4 hz hC hF
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero,eq_sub_iff_add_eq] at h2
  simpa only [←ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    using And.intro h1 h2

end HaslerCofactorResidues
#print axioms HaslerCofactorResidues.tests
#print axioms HaslerCofactorResidues.prime_tests
