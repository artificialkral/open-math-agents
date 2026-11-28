import HaslerMergedLadder
import HaslerOrderInterface

namespace HaslerSuccessorObstruction

open private order_test from HaslerOrderInterface

/-- A geometric sum introduces no divisor of an admissible modulus N
when its length is coprime both to N and to the period. -/
theorem geom_coprime {N d m : ℕ} (hN : orderOf (2 : ZMod N) ∣ d)
    (hd : d.Coprime m) (hm : N.Coprime m) (n : ℕ) :
    N.Coprime (∑ i ∈ Finset.range m, (2^n : ℕ)^i) := by
  by_contra hbad
  obtain ⟨q,hq,hqN,hqS⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hqM := (order_test _ _).mp hN
  have hqd : orderOf (2 : ZMod q) ∣ d := (order_test _ _).mpr (hqN.trans hqM)
  have hmul : q ∣ (2:ℕ)^(n*m)-1 := by
    rw [pow_mul,← geom_sum_mul_of_one_le (Nat.one_le_pow n 2 (by decide)) m]
    exact hqS.trans (dvd_mul_right _ _)
  have hqnm := (order_test _ _).mpr hmul
  have hqn := (hd.coprime_dvd_left hqd).dvd_mul_right.mp hqnm
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hqn
  have hqm : q ∣ m := (ZMod.natCast_eq_zero_iff _ _).mp
    (by simpa [hpow] using (ZMod.natCast_eq_zero_iff _ _).mpr hqS)
  exact hq.not_dvd_one ((hm.gcd_eq_one) ▸ Nat.dvd_gcd hqN hqm)

/-- The entire tower of geometric sums of any 255-smooth length is
coprime to both successors at every base 2^n, with no size cutoff. -/
theorem successor_tower {k t m j : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (ho : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hp : orderOf (2 : ZMod (k+1)) ∣ k) (hs : orderOf (2 : ZMod (k^2+1)) ∣ k)
    (hm : m ∣ 255^j) (n : ℕ) :
    ((k+1)*(k^2+1)).Coprime (∑ i ∈ Finset.range m, (2^n : ℕ)^i) := by
  have h := HaslerPartial.h2_predecessor_dvd_255 hk ht ho hdk
  have hk1 : k ≡ 1 [MOD 255] := (Nat.modEq_of_dvd' hk.le h).symm
  have hc : k.Coprime 255 := hk1.gcd_eq.trans (by decide)
  have hc1 : (k+1).Coprime 255 := (hk1.add_right 1).gcd_eq.trans (by decide)
  have hc2 : (k^2+1).Coprime 255 := ((hk1.pow 2).add_right 1).gcd_eq.trans (by decide)
  have hkm := (hc.pow_right j).coprime_dvd_right hm
  exact Nat.Coprime.mul_left (geom_coprime hp hkm ((hc1.pow_right j).coprime_dvd_right hm) n)
    (geom_coprime hs hkm ((hc2.pow_right j).coprime_dvd_right hm) n)

/-- A genuine quadratic-successor obstruction detected directly on the
Mersenne complement. The linear successor order is unrestricted. -/
theorem complement_73 {k t C : ℕ} (hk : 1 < k) (ht : 5 ≤ t)
    (ho : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k)
    (hC : 2^(2^t)-1 = (k-1)*C) (ht6 : t ≡ 5 [MOD 6]) (hc : C ≡ 38 [MOD 73]) :
    ¬ orderOf (2 : ZMod (k^2+1)) ∣ k := by
  have hk1 := HaslerPartial.h2_predecessor_dvd_255 hk ht ho hdk
  have hk3 : k ≡ 1 [MOD 3] := (Nat.modEq_of_dvd' hk.le hk1).symm.of_dvd (by decide)
  have hd9 : (2:ℕ)^t ≡ 5 [MOD 9] := by
    have z := pow_eq_pow_of_modEq ht6 (by decide : (2 : ZMod 9)^6 = 1)
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact z.trans (by decide))
  have hd73 : (2:ℕ)^(2^t) ≡ 32 [MOD 73] := by
    have z := pow_eq_pow_of_modEq hd9 (by decide : (2 : ZMod 73)^9 = 1)
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact z.trans (by decide))
  have hcoord : C*k = (2^(2^t)-1)+C := by
    rw [hC,mul_comm C k]
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hk.le]
    ring
  have hM := hd73.sub (Nat.one_le_pow _ 2 (by decide)) (by decide : 1 ≤ 32)
    (Nat.ModEq.rfl : 1 ≡ 1 [MOD 73])
  have hsum := hM.add hc
  rw [← hcoord] at hsum
  have ha : 38*k ≡ 69 [MOD 73] := (hc.symm.mul_right k).trans hsum
  have hb := ha.mul_left 25
  have hk73 : k ≡ 46 [MOD 73] := by
    rw [← Nat.mul_assoc] at hb
    have hl : k ≡ 25*38*k [MOD 73] := by
      simpa only [one_mul] using (show 1 ≡ 25*38 [MOD 73] by decide).mul_right k
    exact hl.trans (hb.trans (by decide))
  intro hs
  have hx : 73 ∣ k^2+1 := Nat.modEq_zero_iff_dvd.mp (((hk73.pow 2).add_right 1).trans (by decide))
  have hloc := (order_test _ _).mpr (hx.trans ((order_test _ _).mp hs))
  have hord : orderOf (2 : ZMod 73) = 9 := (orderOf_eq_iff (by decide : 0 < 9)).mpr
    ⟨by decide, by intro i hi hz; interval_cases i <;> decide⟩
  rw [hord] at hloc
  exact (by decide : ¬ 0 ≡ 1 [MOD 3]) ((Nat.modEq_zero_iff_dvd.mpr ((by decide : 3 ∣ 9).trans hloc)).symm.trans hk3)

/-- Omitting a Fermat factor gives actual predecessor candidates in the
forbidden class. The two layer indices can vary independently subject to the
displayed size inequalities. The earlier factor 7 does not divide k+1. -/
theorem omitted_fermat {i j : ℕ} (hlo : 6*i+5 ≤ 6*j+5) (hhi : 6*j+5 ≤ 2^(6*i+3)) :
    let t := 6*j+5
    let v := 2^(6*i+3)
    let C := 2^v+1
    ∃ k : ℕ, 1 < k ∧ 2^(2^t)-1 = (k-1)*C ∧
      orderOf (2 : ZMod (k-1)) = 2^t ∧ 2^t ∣ k ∧
      (¬ ∃ a : ℕ, k = 2^a) ∧ ¬7 ∣ k+1 ∧ ¬ orderOf (2 : ZMod (k^2+1)) ∣ k := by
  let t := 6*j+5
  let v : ℕ := 2^(6*i+3)
  let C := 2^v+1
  let D : ℕ := 2^t
  have hv : 0 < v := by dsimp [v]; positivity
  have hpow : 1 < (2:ℕ)^v := one_lt_pow₀ (by decide) hv.ne'
  have hCpos : 0 < C := Nat.succ_pos _
  have hhalf : v < 2^(t-1) := by
    dsimp [v,t]
    exact pow_right_strictMono₀ (by decide : 1 < (2:ℕ)) (by omega)
  have hhalf' : D = 2^(t-1)+2^(t-1) := by
    dsimp [D]; rw [← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel (by dsimp [t]; omega)]
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hM : C ∣ 2^D-1 := by
    have hd : 2*v ∣ D := by
      dsimp [v,D,t]
      rw [← pow_succ']
      exact pow_dvd_pow _ (by omega)
    obtain ⟨z,hz⟩ := hd
    have hx : C ∣ 2^(2*v)-1 := by
      refine ⟨2^v-1,?_⟩; dsimp [C]; rw [mul_comm 2 v,pow_mul]
      apply Nat.sub_eq_of_eq_add
      have hc : (2:ℕ)^v-1+1 = 2^v := Nat.sub_add_cancel hpow.le
      generalize (2:ℕ)^v = y at *; generalize y-1 = w at *; rw [← hc]; ring
    rw [hz,pow_mul]
    exact hx.trans (Nat.sub_one_dvd_pow_sub_one _ _)
  obtain ⟨P,hP⟩ := hM
  have hP' : (2:ℕ)^D-1 = P*C := hP.trans (mul_comm C P)
  have hCsmall : C ≤ 2^(2^(t-1)) := by
    dsimp [C]
    exact pow_right_strictMono₀ (by decide : 1 < (2:ℕ)) hhalf
  have hroll : 2^(2^(t-1)) ≤ P := by
    by_contra! hlt
    have hstrong := Nat.mul_le_mul_right (2^(2^(t-1))) (by omega : P+1 ≤ 2^(2^(t-1)))
    have hweak := Nat.mul_le_mul_left P hCsmall
    rw [Nat.add_mul,one_mul] at hstrong
    have heq : (2:ℕ)^D = 2^(2^(t-1))*2^(2^(t-1)) := by conv_lhs => rw [hhalf',pow_add]
    have hgt : 1 < (2:ℕ)^(2^(t-1)) := one_lt_pow₀ (by decide) (by positivity)
    omega
  have hk : 1 < P+1 := by have := Nat.one_le_pow (2^(t-1)) 2 (by decide); omega
  have hred : D ∣ P+1 := by
    have hDC : D ∣ (2:ℕ)^v := pow_dvd_pow _ hhi
    have hCD : C ≡ 1 [MOD D] := by simpa [C] using (Nat.modEq_zero_iff_dvd.mpr hDC).add_right 1
    have hDD : D ∣ (2:ℕ)^D := pow_dvd_pow _ (Nat.lt_two_pow_self (n := t)).le
    have hM1 : P*C+1 ≡ 0 [MOD D] := by rw [← hP',Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]; exact Nat.modEq_zero_iff_dvd.mpr hDD
    exact Nat.modEq_zero_iff_dvd.mp ((by simpa using (hCD.symm.mul_left P).add_right 1 : P+1 ≡ P*C+1 [MOD D]).trans hM1)
  let d := orderOf (2 : ZMod P)
  have hd : d ∣ D := (order_test _ _).mpr (hP' ▸ dvd_mul_right _ _)
  have hdpos := Nat.pos_of_dvd_of_pos hd hDpos
  have hdlarge : 2^(t-1) < d := by
    by_contra! hh
    have hdiv := (order_test P d).mp (dvd_refl d)
    have hle := Nat.le_of_dvd (by have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hdpos.ne'; omega : 0 < 2^d-1) hdiv
    have hmon := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
    omega
  have he : d = D := by
    obtain ⟨w,hw⟩ := hd
    rcases w with _|_|z
    · rw [Nat.mul_zero] at hw; omega
    · omega
    · have h := Nat.mul_le_mul_left d (show 2 ≤ z+2 by omega)
      change D = d*(z+2) at hw
      omega
  have ht6 : t ≡ 5 [MOD 6] := by dsimp [t,Nat.ModEq]; omega
  have hu6 : 6*i+3 ≡ 3 [MOD 6] := by dsimp [Nat.ModEq]; omega
  have hv9 : v ≡ 8 [MOD 9] := by
    have z := pow_eq_pow_of_modEq hu6 (by decide : (2 : ZMod 9)^6 = 1)
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by change ((2^(6*i+3) : ℕ) : ZMod 9) = _; push_cast; exact z.trans (by decide))
  have hx73 : (2:ℕ)^v ≡ 37 [MOD 73] := by
    have z := pow_eq_pow_of_modEq hv9 (by decide : (2 : ZMod 73)^9 = 1)
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact z.trans (by decide))
  have hord : orderOf (2 : ZMod ((P+1)-1)) = 2^t := by simpa only [Nat.add_sub_cancel] using he
  have hcEq : 2^(2^t)-1 = (P+1-1)*C := by simpa only [Nat.add_sub_cancel] using hP'
  have hnon : ¬ ∃ a : ℕ, P+1 = 2^a := by
    rintro ⟨a,ha⟩
    have ha0 : 0 < a := by
      by_contra! hz; rw [show a=0 by omega,pow_zero] at ha; omega
    have hadiv : d ∣ a := (order_test P a).mpr (by rw [← ha,Nat.add_sub_cancel])
    have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (he ▸ Nat.le_of_dvd ha0 hadiv : D ≤ a)
    have htwo : 2 ≤ C := by dsimp [C]; omega
    have hgt := Nat.mul_le_mul_left P htwo
    omega
  refine ⟨P+1,hk,hcEq,hord,hred,hnon,?_,complement_73 hk (by dsimp [t]; omega) hord hred hcEq ht6 (hx73.add_right 1)⟩
  have hC7 : C ≡ 5 [MOD 7] := by
    have h2 := hv9.of_dvd (by decide : 3 ∣ 9)
    have z := pow_eq_pow_of_modEq h2 (by decide : (2 : ZMod 7)^3 = 1)
    have hx : (2:ℕ)^v ≡ 4 [MOD 7] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact z.trans (by decide))
    exact hx.add_right 1
  have hM7 : (2:ℕ)^D ≡ 4 [MOD 7] := by
    have h2 := pow_eq_pow_of_modEq (ht6.of_dvd (by decide : 2 ∣ 6)) (by decide : (2 : ZMod 3)^2 = 1)
    have hh : D ≡ 2 [MOD 3] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by change ((2^t : ℕ) : ZMod 3) = _; push_cast; exact h2.trans (by decide))
    have z := pow_eq_pow_of_modEq hh (by decide : (2 : ZMod 7)^3 = 1)
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact z.trans (by decide))
  have hz := hM7.sub (Nat.one_le_pow _ _ (by decide)) (by decide : 1 ≤ 4) (Nat.ModEq.rfl : 1 ≡ 1 [MOD 7])
  rw [hP'] at hz
  have hg : P*5 ≡ 3 [MOD 7] := (hC7.symm.mul_left P).trans hz
  change P*5%7 = 3 at hg
  omega

end HaslerSuccessorObstruction
#print axioms HaslerSuccessorObstruction.geom_coprime
#print axioms HaslerSuccessorObstruction.successor_tower
#print axioms HaslerSuccessorObstruction.complement_73

#print axioms HaslerSuccessorObstruction.omitted_fermat