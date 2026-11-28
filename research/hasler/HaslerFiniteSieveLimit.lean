import HaslerOrderInterface
import Mathlib.Data.Fintype.Pigeonhole
import Batteries.Tactic.OpenPrivate

namespace HaslerFiniteSieveLimit

open private order_test from HaslerOrderInterface

private theorem generic {M u r : ℕ} (hM : Odd M) (hu : 2 ≤ u) (hsize : u+r+2 ≤ 2^u)
    (horb : ((2:ℕ)^(2^u))^(2^(r+1)) ≡ 2^(2^u) [MOD M]) :
    let t := u+r+2
    let x := 2^(2^u)
    ∃ k : ℕ, x ∣ k ∧ 1 < k ∧ ¬ (∃ a : ℕ, k = 2^a) ∧
      (k ≡ x [MOD M]) ∧ (k-1)*(x+1) = 2^(2^t)-1 ∧
      orderOf (2 : ZMod (k-1)) = 2^t ∧ 2^t ∣ k := by
  let x : ℕ := 2^(2^u)
  let A := x^(2^(r+1))
  let t := u+r+2
  let D := (2:ℕ)^t
  let v := (2:ℕ)^u
  let E := v*2^(r+1)
  have hx : 1 < x := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (pow_ne_zero _ (by decide))
  have hA : 1 < A := one_lt_pow₀ hx (pow_ne_zero _ (by decide))
  have hA2 : A = 2^E := by dsimp [A,x,E,v]; rw [pow_mul]
  have hD : D = E*2 := by dsimp [D,E,v,t]; rw [← pow_add,← pow_succ]; congr 1
  have hAM : A ≡ x [MOD M] := horb
  have hxsquare : x+1 ∣ x^2-1 := by
    refine ⟨x-1,?_⟩
    apply Nat.sub_eq_of_eq_add
    have he := Nat.sub_add_cancel hx.le; generalize x-1 = z at *; rw [← he]; ring
  have hq : x+1 ∣ A-1 := by
    dsimp [A]; rw [pow_succ',pow_mul]
    exact hxsquare.trans (Nat.sub_one_dvd_pow_sub_one _ _)
  obtain ⟨Q,hQ⟩ := hq
  have hQpos : 0 < Q := by
    by_contra! hh
    rw [show Q=0 by omega,mul_zero] at hQ; omega
  let P := Q*(A+1)
  have hP : A+1 ≤ P := Nat.le_mul_of_pos_left _ hQpos
  have hfac : P*(x+1) = 2^D-1 := by
    rw [hD,pow_mul,← hA2]
    calc
      P*(x+1) = (x+1)*Q*(A+1) := by dsimp [P]; ring
      _ = A^2-1 := by
        rw [← hQ]
        apply Nat.eq_sub_of_add_eq
        have ha := Nat.sub_add_cancel hA.le; generalize A-1 = z at *; rw [← ha]; ring
  have hK : (P+1)*(x+1) = A^2+x := by
    rw [Nat.add_mul,one_mul,hfac,hD,pow_mul,← hA2]
    have := Nat.one_le_pow 2 A hA.le; omega
  have hcop : M.Coprime (x+1) := by
    by_contra hn
    obtain ⟨q,hpr,hqm,hqx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hxq : (x : ZMod q) = -1 := by
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr hqx; push_cast at z
      exact eq_neg_of_add_eq_zero_left z
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hAM.of_dvd hqm)
    have hh' : (x : ZMod q)^(2*2^r) = x := by
      dsimp [A] at hh; push_cast at hh; rwa [pow_succ'] at hh
    rw [hxq,pow_mul,neg_one_sq,one_pow] at hh'
    have hq2 : (2 : ZMod q) = 0 := by linear_combination hh'
    exact hM.not_two_dvd_nat (((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp hq2)) ▸ hqm)
  have hKM : P+1 ≡ x [MOD M] := by
    apply Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one
    rw [hK,show x*(x+1) = x^2+x by ring]
    exact (hAM.pow 2).add_right x
  have hxK : x ∣ P+1 := by
    have hxd : x ∣ A := dvd_pow_self x (pow_ne_zero _ (by decide))
    have hboth := dvd_add ((hxd.trans (dvd_pow_self A (by decide : 2 ≠ 0)))) (dvd_refl x)
    rw [← hK] at hboth
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).dvd_mul_right.mp hboth
  have hxD : D ∣ x := pow_dvd_pow _ hsize
  let d := orderOf (2 : ZMod P)
  have hd : d ∣ D := (order_test P D).mpr ⟨x+1,hfac.symm⟩
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hdpos := Nat.pos_of_dvd_of_pos hd hDpos
  have hlarge : E < d := by
    by_contra! hh
    have hp := (order_test P d).mp (dvd_refl d)
    have hp2 := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hdpos.ne'
    have hle := Nat.le_of_dvd (by omega : 0 < 2^d-1) hp
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
    rw [← hA2] at h; omega
  have heq : d=D := by
    obtain ⟨w,hw⟩ := hd
    rcases w with _|_|b
    · rw [mul_zero] at hw; omega
    · change D = d*1 at hw; simpa using hw.symm
    · have hh := Nat.mul_le_mul_left d (show 2 ≤ b+2 by omega)
      change D = d*(b+2) at hw; omega
  have hnon : ¬ ∃ a : ℕ, P+1 = 2^a := by
    rintro ⟨a,ha⟩
    have ha0 : 0 < a := by by_contra! hz; rw [show a=0 by omega,pow_zero] at ha; omega
    have had : d ∣ a := (order_test P a).mpr (by rw [← ha,Nat.add_sub_cancel])
    have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (heq ▸ Nat.le_of_dvd ha0 had : D ≤ a)
    have hm := Nat.mul_le_mul_left P (by omega : 2 ≤ x+1)
    omega
  exact ⟨P+1,hxK,by omega,hnon,hKM,by simpa using hfac,by simpa only [Nat.add_sub_cancel] using heq,hxD.trans hxK⟩

/-- No fixed finite list of local moduli suffices to eliminate the entire
single-Fermat-complement family. The modulus M may contain prime powers. -/
theorem no_finite_sieve (M B : ℕ) (hM : Odd M) :
    ∃ k u t : ℕ, let x := (2:ℕ)^(2^u)
      B < k ∧ 2 ≤ u ∧ 5 ≤ t ∧ (¬∃ a : ℕ, k = 2^a) ∧
      x ∣ k ∧ (k ≡ x [MOD M]) ∧ (k-1)*(x+1) = 2^(2^t)-1 ∧
      orderOf (2 : ZMod (k-1)) = 2^t ∧ 2^t ∣ k ∧ (∀ q : ℕ, q ∣ M → q ∣ k^4-1 → orderOf (2 : ZMod q) ∣ k) := by
  let : NeZero M := ⟨hM.pos.ne'⟩
  let f : ℕ → ZMod M := fun i => 2^(2^i : ℕ)
  have hcycle : ∃ a b : ℕ, a < b ∧ f b = f a := by
    obtain ⟨a,b,hab,hh⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,hh.symm⟩
    · exact ⟨b,a,h,hh⟩
  obtain ⟨a,b,hab,hcycle⟩ := hcycle
  let r := b-a-1
  let c := r+B+5
  let u := a+c
  let x : ℕ := 2^(2^u)
  have hu : 2 ≤ u := by dsimp [u,c]; omega
  have hbound : u+r+2 ≤ 2^u := by
    have hh := Nat.lt_two_pow_self (n := u-1)
    have he : (2:ℕ)^u = 2^(u-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ u)]
    have hr : r+2 ≤ u := by dsimp [u,c]; omega
    omega
  have horb : x^(2^(r+1)) ≡ x [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hh := congrArg (fun z : ZMod M => z^(2^c : ℕ)) hcycle
    change ((2:ZMod M)^(2^b))^(2^c) = (2^(2^a))^(2^c) at hh
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add] at hh
    dsimp [x]; push_cast
    rw [← pow_mul,← pow_add]
    have he : u+(r+1) = b+c := by dsimp [u,r]; omega
    rw [he]; exact hh
  obtain ⟨k,hxk,hk,hnp,hKM,hfac,hord,hdk⟩ := generic hM hu hbound horb
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hxle : x ≤ k := Nat.le_of_dvd (by omega) hxk
  have hxB : B < x := by
    have hBu : B < u := by dsimp [u,c]; omega
    exact (hBu.trans (Nat.lt_two_pow_self (n := u))).trans (Nat.lt_two_pow_self (n := 2^u))
  have htest : x^4-1 ∣ 2^x-1 := by
    apply HaslerPartial.pow_two_divisibility_iff.mpr
    rw [show (2:ℕ)^u*4 = 2^(u+2) by rw [pow_add 2 u 2]; rfl]
    exact pow_dvd_pow _ (by omega)
  refine ⟨k,u,u+r+2,by omega,hu,by dsimp [u,c]; omega,hnp,hxk,hKM,hfac,hord,hdk,?_⟩
  intro q hqM hqk
  have hkx := ((hKM.of_dvd hqM).pow 4).sub (Nat.one_le_pow _ _ hk.le) (Nat.one_le_pow _ _ hxpos) (Nat.ModEq.rfl : 1 ≡ 1 [MOD q])
  have hqx : q ∣ x^4-1 := (hkx.dvd_iff (dvd_refl q)).mp hqk
  exact ((order_test q x).mpr (hqx.trans htest)).trans hxk

end HaslerFiniteSieveLimit
#print axioms HaslerFiniteSieveLimit.no_finite_sieve
