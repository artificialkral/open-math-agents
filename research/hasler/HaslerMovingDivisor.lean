import HaslerAurifeuillean
import HaslerTerminalOddFactor

namespace HaslerMovingDivisor
open private order_test from HaslerOrderInterface

/-- One of the two integral factors of 2^(2(2b+1))+1. -/
def factor (b : ℕ) : ℕ := 2*2^b*(2^b-1)+1

theorem arithmetic {b : ℕ} (hb : 0<b) (h4 : 4∣b) :
    1<factor b ∧ (factor b).Coprime 15 ∧ factor b∣2^(4*(2*b+1))-1 := by
  let y := (2:ℕ)^b
  have hy : 1<y := one_lt_pow₀ (by decide : 1<(2:ℕ)) hb.ne'
  have hy15 : y≡1 [MOD 15] := by
    obtain ⟨v,hv⟩ := h4
    dsimp [y];rw [hv,pow_mul]
    simpa only [one_pow] using (by decide : (2:ℕ)^4≡1 [MOD 15]).pow v
  have hres : factor b≡1 [MOD 15] := by
    have hs := hy15.sub hy.le (by decide : (1:ℕ)≤1) (Nat.ModEq.rfl : 1≡1 [MOD 15])
    exact (((hy15.mul_left 2).mul hs).add_right 1)
  have hpos : 0<2*y*(y-1) := Nat.mul_pos (by omega) (by omega)
  have hq : factor b∣2^(2*(2*b+1))+1 := by
    have hy' : 2^(2*b+1)=2*y^2 := by dsimp [y]; rw [pow_succ,mul_comm 2 b,pow_mul];ring
    rw [mul_comm 2 (2*b+1),pow_mul,hy']
    refine ⟨2*y*(y+1)+1,?_⟩
    change (2*y^2)^2+1=(2*y*(y-1)+1)*(2*y*(y+1)+1)
    have hs := Nat.sub_add_cancel hy.le
    generalize y-1=z at hs ⊢
    rw [←hs];ring
  have hY : 1≤(2:ℕ)^(2*(2*b+1)) := Nat.one_le_pow _ _ (by decide)
  have hh : 2^(4*(2*b+1))-1=(2^(2*(2*b+1))+1)*(2^(2*(2*b+1))-1) := by
    rw [show 4*(2*b+1)=(2*(2*b+1))*2 by ring,pow_mul]
    apply Nat.sub_eq_of_eq_add
    have hs := Nat.sub_add_cancel hY
    generalize 2^(2*(2*b+1))-1=z at hs ⊢
    rw [←hs];ring
  exact ⟨by change 1<2*y*(y-1)+1;omega,hres.gcd_eq.trans (by decide),
    hh ▸ hq.trans (dvd_mul_right _ _)⟩

/-- Every prime of the moving factor is excluded from 2^k-1 when the
odd part 2b+1 of its defining period is coprime to k. -/
theorem disjoint {k b : ℕ} (hb : 0<b) (h4 : 4∣b) (hc : k.Coprime (2*b+1)) :
    (factor b).Coprime (2^k-1) := by
  obtain ⟨_,hsep,hper⟩ := arithmetic hb h4
  by_contra hh
  obtain ⟨q,hq,hqF,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hd := (order_test q k).mpr hqk
  have hf := (order_test q _).mpr (hqF.trans hper)
  have hshort := (hc.coprime_dvd_left hd).dvd_mul_right.mp hf
  exact hq.not_dvd_one (hsep.gcd_eq_one ▸ Nat.dvd_gcd hqF ((order_test q 4).mp hshort))

/-- A congruence of the entire omitted cofactor suffices. All multiplicities
in the moving Aurifeuillean factor divide the quadratic successor. -/
theorem quadratic {k D C b : ℕ} (hk : 1<k) (hb : 0<b) (h4 : 4∣b)
    (hz : D+2*b≡0 [MOD 4*(2*b+1)])
    (hC : 2^D-1=(k-1)*C) (hc : C≡2^b+1 [MOD factor b]) :
    factor b∣k^2+1 := by
  let F := factor b
  let y := (2:ℕ)^b
  let Y := (y:ZMod F)
  let E := (2:ZMod F)^D
  have hy : 1<y := one_lt_pow₀ (by decide : 1<(2:ℕ)) hb.ne'
  have hQ : 2*Y^2-2*Y+1=0 := by
    have h := ZMod.natCast_self F
    change (((2*y*(y-1)+1:ℕ):ZMod F))=0 at h
    push_cast [Nat.cast_sub hy.le] at h
    dsimp [Y];linear_combination h
  have hper := orderOf_dvd_iff_pow_eq_one.mp ((order_test F _).mpr (arithmetic hb h4).2.2)
  have hEY : E*Y^2=1 := by
    have h := pow_eq_pow_of_modEq hz hper
    rw [pow_zero,pow_add,mul_comm 2 b,pow_mul] at h
    simpa only [E,Y,y,Nat.cast_pow,Nat.cast_ofNat] using h
  have hnat : (k-1)*C+1=2^D := hC ▸ Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
  have he := congrArg (fun z : ℕ ↦ (z:ZMod F)) hnat
  have hcoef : (C:ZMod F)=Y+1 := by
    simpa only [Y,y,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  push_cast [Nat.cast_sub hk.le] at he
  rw [hcoef] at he
  change ((k:ZMod F)-1)*(Y+1)+1=E at he
  have h5 : IsUnit (5:ZMod F) := by
    have hh : (5:ℕ).Coprime F := ((arithmetic hb h4).2.1.of_dvd_right (by decide : 5∣15)).symm
    simpa using (ZMod.isUnit_iff_coprime 5 F).mpr hh
  have hunit : IsUnit (Y+1) := isUnit_of_mul_isUnit_left (y:=4-2*Y)
    (show IsUnit ((Y+1)*(4-2*Y)) by rwa [show (Y+1)*(4-2*Y)=5 by linear_combination -hQ])
  have hrel : (k:ZMod F)*Y^2=Y^2-Y+1 := by
    apply hunit.mul_right_inj.mp
    linear_combination Y^2*he+hEY
  have hzero : ((k:ZMod F)^2+1)*Y^4=0 := by
    linear_combination ((k:ZMod F)*Y^2+(Y^2-Y+1))*hrel+(Y^2+1)*hQ
  have huY : IsUnit Y := isUnit_of_mul_isUnit_right
    (show IsUnit ((E*Y)*Y) by rw [mul_assoc,←pow_two,hEY];exact isUnit_one)
  apply (ZMod.natCast_eq_zero_iff (k^2+1) F).mp
  push_cast
  exact (huY.pow 4).mul_left_eq_zero.mp hzero

open private interval_identity from HaslerTerminalOddFactor

/-- Entire omitted intervals of this length have product one modulo the
moving divisor, independently of their starting index above the first two. -/
theorem neutral_interval {w n b : ℕ} (hw : 2≤w) (hb : 0<b) (h4 : 4∣b)
    (hn : 2^n≡1 [MOD 2*b+1]) :
    (∏ j∈Finset.range (w+n) \ Finset.range w, ((2:ℕ)^(2^j)+1))≡1 [MOD factor b] := by
  let F := factor b
  let z := (2:ZMod F)^(2^w)
  have hper := orderOf_dvd_iff_pow_eq_one.mp ((order_test F _).mpr (arithmetic hb h4).2.2)
  have h4d : 4∣2^w := pow_dvd_pow 2 hw
  have hz : z^(2*b+1)=1 := by
    rw [show z^(2*b+1)=(2:ZMod F)^(2^w*(2*b+1)) by simp only [z,pow_mul]]
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact (orderOf_dvd_of_pow_eq_one hper).trans (mul_dvd_mul_right h4d _)
  have hcop := disjoint (k:=2^w) hb h4
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣2*b+1)).pow_left w)
  have hu' := (ZMod.isUnit_iff_coprime (2^(2^w)-1) F).mpr hcop.symm
  have hu : IsUnit (z-1) := by
    simpa only [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)),Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,z] using hu'
  let P := ∏ j∈Finset.range (w+n) \ Finset.range w, ((2:ℕ)^(2^j)+1)
  have hh := interval_identity (X:=2) (by decide) (Nat.le_add_right w n)
  change (2^(2^w)-1)*P=2^(2^(w+n))-1 at hh
  have he := congrArg (fun v : ℕ ↦ (v:ZMod F)) hh
  push_cast [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide))] at he
  rw [pow_add 2 w n,pow_mul,show ((2:ZMod F)^(2^w))=z by rfl] at he
  have hzz : z^(2^n)=z := by simpa only [pow_one] using pow_eq_pow_of_modEq hn hz
  rw [hzz] at he
  apply (ZMod.natCast_eq_natCast_iff P 1 F).mp
  rw [Nat.cast_one]
  apply hu.mul_right_inj.mp
  simpa only [mul_one] using he

end HaslerMovingDivisor
#print axioms HaslerMovingDivisor.arithmetic
#print axioms HaslerMovingDivisor.disjoint
#print axioms HaslerMovingDivisor.quadratic
#print axioms HaslerMovingDivisor.neutral_interval
