import HaslerOrderInterface
import Batteries.Tactic.OpenPrivate

namespace HaslerPredecessorFamily

open private order_test from HaslerOrderInterface

/-- An unbounded family of nonpowers passing the exact predecessor test.
The linear successor rejects every member. -/
theorem family (j : ℕ) :
    let t := 2*j+6
    let v := 2^(2*j+4)
    let x := 2^v
    let k := (x-1)*(x^2+1)+1
    orderOf (2 : ZMod (k-1)) = 2^t ∧ 2^t ∣ k ∧
      (¬ ∃ s : ℕ, k = 2^s) ∧ ¬ orderOf (2 : ZMod (k+1)) ∣ k := by
  let v : ℕ := 2^(2*j+4)
  let x : ℕ := 2^v
  let k : ℕ := (x-1)*(x^2+1)+1
  change orderOf (2 : ZMod (k-1)) = 2^(2*j+6) ∧ 2^(2*j+6) ∣ k ∧
    (¬ ∃ s : ℕ, k = 2^s) ∧ ¬ orderOf (2 : ZMod (k+1)) ∣ k
  have hv : 0 < v := by dsimp [v]; positivity
  have hx : 2 ≤ x := by exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) hv.ne'
  have hxs : x-1+1 = x := by omega
  have hfac : k = x*(x*(x-1)+1) := by
    dsimp [k]; generalize x-1 = z at *; rw [← hxs]; ring
  have heD : (2:ℕ)^(2*j+6) = 4*v := by
    dsimp [v]; rw [show 2*j+6 = (2*j+4)+2 by omega,pow_add]; ring
  have hm : k-1 ∣ 2^(4*v)-1 := by
    refine ⟨x+1,?_⟩
    rw [mul_comm 4 v,pow_mul]; change x^4-1 = (k-1)*(x+1)
    dsimp [k]
    apply Nat.sub_eq_of_eq_add
    generalize x-1 = z at *; rw [← hxs]; ring
  let d := orderOf (2 : ZMod (k-1))
  have hd : d ∣ 4*v := (order_test _ _).mpr hm
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hd2 : 2*v < d := by
    by_contra! hsmall
    have hdiv := (order_test (k-1) d).mp (dvd_refl d)
    have hle := Nat.le_of_dvd (by have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hdpos.ne'; omega : 0 < 2^d-1) hdiv
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hsmall
    rw [mul_comm 2 v,pow_mul] at hpow
    change 2^d ≤ x^2 at hpow
    have hpred : x^2+1 ≤ k-1 := by
      change x^2+1 ≤ ((x-1)*(x^2+1)+1)-1
      rw [Nat.add_sub_cancel]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have he : d = 4*v := by
    obtain ⟨w,hw⟩ := hd
    rcases w with _|_|w
    · simp_all
    · omega
    · have h := Nat.mul_le_mul_left d (show 2 ≤ w+2 by omega)
      change 4*v = d*(w+2) at hw
      omega
  have heven : 2 ∣ x := dvd_pow_self 2 hv.ne'
  have hxdiv : x ∣ k := hfac ▸ dvd_mul_right _ _
  have hdvd : 2^(2*j+6) ∣ x := by
    apply pow_dvd_pow
    have h := (2*j+3).lt_two_pow_self
    dsimp [v]; rw [show 2*j+4 = (2*j+3)+1 by omega,pow_succ]; omega
  have hv3 : v ≡ 1 [MOD 3] := by
    dsimp [v]; rw [show 2*j+4 = 2*(j+2) by omega,pow_mul]
    simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (j+2)
  have hx7 : x ≡ 2 [MOD 7] := by
    have h := pow_eq_pow_of_modEq hv3 (by decide : (2 : ZMod 7)^3 = 1)
    simpa [x] using (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; simpa using h : ((2^v : ℕ) : ZMod 7) = ((2 : ℕ) : ZMod 7))
  have hv2 : 2 ∣ v := dvd_pow_self 2 (by omega : 2*j+4 ≠ 0)
  have hx3 : x ≡ 1 [MOD 3] := by
    obtain ⟨w,hw⟩ := hv2
    dsimp [x]; rw [hw,pow_mul]; simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow w
  have hk7 : k ≡ 6 [MOD 7] := by
    have h := hx7.sub (by omega : 1 ≤ x) (by decide : 1 ≤ 2) (Nat.ModEq.rfl : 1 ≡ 1 [MOD 7])
    exact hfac ▸ (hx7.mul ((hx7.mul h).add_right 1))
  have hk3 : k ≡ 1 [MOD 3] := by
    have h := hx3.sub (by omega : 1 ≤ x) (by decide : 1 ≤ 1) (Nat.ModEq.rfl : 1 ≡ 1 [MOD 3])
    exact hfac ▸ (hx3.mul ((hx3.mul h).add_right 1))
  have hnon : ¬ ∃ s : ℕ, k = 2^s := by
    rintro ⟨s,hs⟩
    have h := pow_eq_pow_of_modEq (Nat.mod_modEq s 3) (by decide : (2 : ZMod 7)^3 = 1)
    have h6 : (2 : ZMod 7)^s = 6 := by
      rw [hs] at hk7
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk7
    rw [h6] at h
    have hlt := Nat.mod_lt s (by decide : 0 < 3)
    generalize s%3 = b at h hlt
    interval_cases b <;> revert h <;> decide
  refine ⟨he.trans heD.symm,hdvd.trans hxdiv,hnon,?_⟩
  intro hsucc
  have h7 : 7 ∣ k+1 := Nat.modEq_zero_iff_dvd.mp (hk7.add_right 1)
  have hper := (order_test 7 k).mpr (h7.trans ((order_test _ _).mp hsucc))
  have h3 : orderOf (2 : ZMod 7) = 3 := by
    apply orderOf_eq_prime <;> decide
  rw [h3] at hper
  have hf := (Nat.modEq_zero_iff_dvd.mpr hper).symm.trans hk3
  exact (by decide : ¬ 0 ≡ 1 [MOD 3]) hf

end HaslerPredecessorFamily
#print axioms HaslerPredecessorFamily.family