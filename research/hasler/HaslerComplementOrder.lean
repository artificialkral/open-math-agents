import HaslerAurifeuilleOrder
import HaslerOrderInterface
import Batteries.Tactic.OpenPrivate

namespace HaslerComplementOrder

open private order_test from HaslerOrderInterface

/-- A congruence of an arbitrary complementary divisor forces the whole
Aurifeuillean divisor, including its multiplicities, into the quadratic successor. -/
theorem quadratic_factor {k C D b L Q : ℕ} (hk : 1 < k) (hb : 0 < b) (h4 : 4 ∣ b)
    (hL : L = 2*b+1) (hQ : Q = 2*2^b*(2^b-1)+1)
    (hD : D+2*b ≡ 0 [MOD 4*L]) (hC : 2^D-1 = (k-1)*C)
    (hr : C ≡ 2^b+1 [MOD Q]) : Q ∣ k^2+1 := by
  let Y := (2 : ZMod Q)^b
  have hy : (1:ℕ) ≤ 2^b := Nat.one_le_pow _ _ (by decide)
  have hZ : 2*Y^2-2*Y+1 = 0 := by
    have hz := ZMod.natCast_self Q
    conv_lhs at hz => arg 1; rw [hQ]
    push_cast [Nat.cast_sub hy] at hz
    dsimp [Y]; linear_combination hz
  have hper : (2 : ZMod Q)^(4*L) = 1 := by
    rw [← (HaslerAurifeuilleOrder.exact_order (by omega : 2 ≤ b) hL hQ).2]
    exact pow_orderOf_eq_one _
  let E := (2 : ZMod Q)^D
  have hEY : E*Y^2 = 1 := by
    have h := pow_eq_pow_of_modEq hD hper
    rw [pow_zero,pow_add,mul_comm 2 b,pow_mul] at h
    exact h
  have hcast : (C : ZMod Q) = Y+1 := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Y] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
  have hkC : k*C+1 = 2^D+C := by
    have h1 := Nat.sub_add_cancel hk.le
    have h3 := Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
    nlinarith
  have hkq : (k : ZMod Q)*(Y+1) = E+Y := by
    have hz := congrArg (fun a : ℕ => (a : ZMod Q)) hkC
    push_cast at hz
    rw [hcast] at hz
    dsimp [E]; linear_combination hz
  have hy5 : (2:ℕ)^b ≡ 1 [MOD 5] := by
    obtain ⟨m,hm⟩ := h4
    rw [hm,pow_mul]
    simpa only [one_pow] using (by decide : (2:ℕ)^4 ≡ 1 [MOD 5]).pow m
  have hQ5 : Q ≡ 1 [MOD 5] := by
    rw [hQ]
    have hz := hy5.sub hy (by decide : 1 ≤ 1) (Nat.ModEq.refl 1)
    simpa only [Nat.sub_self,Nat.mul_zero,Nat.zero_add] using
      (((hy5.mul_left 2).mul hz).add_right 1)
  have h5 : IsUnit (5 : ZMod Q) := (ZMod.isUnit_iff_coprime 5 Q).2
    (show Q.Coprime 5 from hQ5.gcd_eq.trans (by decide)).symm
  have hunit : IsUnit (Y+1) := by
    apply isUnit_of_mul_isUnit_left (y := 4-2*Y)
    rw [show (Y+1)*(4-2*Y) = 5 by linear_combination -hZ]
    exact h5
  have hrel : (k : ZMod Q)*Y^2 = Y^2-Y+1 := by
    apply hunit.mul_left_injective
    linear_combination Y^2*hkq+hEY
  have hn : ((k : ZMod Q)^2+1)*Y^4 = 0 := by
    linear_combination ((k : ZMod Q)*Y^2+(Y^2-Y+1))*hrel + (Y^2+1)*hZ
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination E^2*hn - ((k : ZMod Q)^2+1)*(E*Y^2+1)*hEY

/-- The same congruence prescribes the entire period 4L at the quadratic
successor. A successful successor test therefore forces 4L to divide k. -/
theorem forced_period {k C D b L Q : ℕ} (hk : 1 < k) (hb : 0 < b) (h4 : 4 ∣ b)
    (hL : L = 2*b+1) (hQ : Q = 2*2^b*(2^b-1)+1)
    (hD : D+2*b ≡ 0 [MOD 4*L]) (hC : 2^D-1 = (k-1)*C) (hr : C ≡ 2^b+1 [MOD Q]) :
    4*L ∣ orderOf (2 : ZMod (k^2+1)) := by
  have hfac := quadratic_factor hk hb h4 hL hQ hD hC hr
  rw [← (HaslerAurifeuilleOrder.exact_order (by omega : 2 ≤ b) hL hQ).2]
  exact (order_test _ _).mpr (hfac.trans ((order_test _ _).mp (dvd_refl _)))

/-- Every positive divisor L = 1 mod 8 of D-1 supplies a concrete test
on C. If the residue matches, every admissible k must absorb L, and if
L also divides the Mersenne number then C must absorb L as well. -/
theorem divisor_test {k C D L : ℕ} (hk : 1 < k) (hpos : 0 < D)
    (h4 : 4 ∣ D) (hL : 1 < L) (hL8 : L%8 = 1) (hLD : L ∣ D-1)
    (hC : 2^D-1 = (k-1)*C)
    (hr : let y := (2:ℕ)^((L-1)/2); C ≡ y+1 [MOD 2*y*(y-1)+1])
    (hs : orderOf (2 : ZMod (k^2+1)) ∣ k) :
    4*L ∣ k ∧ (L ∣ 2^D-1 → L ∣ C) := by
  let b := (L-1)/2
  have hb : 0 < b := by dsimp [b]; omega
  have hb4 : 4 ∣ b := by dsimp [b]; omega
  have he : L = 2*b+1 := by dsimp [b]; omega
  have hc4 : (4:ℕ).Coprime L :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ L)).pow_left 2
  have hd1 := (Nat.modEq_of_dvd' hpos hLD).symm
  have hDL : D+2*b ≡ 0 [MOD 4*L] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc4).mp
    refine ⟨Nat.modEq_zero_iff_dvd.mpr (dvd_add h4 (hb4.trans (dvd_mul_left b 2))),?_⟩
    exact (hd1.add_right (2*b)).trans (Nat.modEq_zero_iff_dvd.mpr (by rw [add_comm,←he]))
  have hh := (forced_period hk hb hb4 he rfl hDL hC hr).trans hs
  refine ⟨hh,fun hM => ?_⟩
  have hlk : L ∣ k := (dvd_mul_left L 4).trans hh
  have hpred : (k-1).Coprime k := by
    rw [show k = k-1+1 from (Nat.sub_add_cancel hk.le).symm]
    simp
  exact (hpred.coprime_dvd_right hlk).symm.dvd_mul_left.mp (hC ▸ hM)

end HaslerComplementOrder
#print axioms HaslerComplementOrder.quadratic_factor
#print axioms HaslerComplementOrder.forced_period

#print axioms HaslerComplementOrder.divisor_test
