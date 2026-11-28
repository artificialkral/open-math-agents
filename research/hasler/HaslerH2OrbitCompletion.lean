import HaslerH2OrbitExclusion

open private transfer from HaslerH2OrbitExclusion

namespace HaslerH2OrbitCompletion

set_option exponentiation.threshold 65536
set_option maxRecDepth 100000

private theorem short_exponents :
    ∀ j : Fin 16, ¬ (65537*2^(j:ℕ)-1 ∣ (2:ℕ)^32768-1) := by decide

/-- The predecessor alone excludes the entire cofactor progression at every
two-adic valuation. No order hypothesis at a successor is necessary. -/
theorem excluded {k m a t : ℕ} (hk : 1 < k) (he : k = m*2^a)
    (hm : Odd m) (hclass : m ≡ 65537 [MOD 2^32768-1])
    (hd : orderOf (2 : ZMod (k-1)) = 2^t) (hdk : 2^t ∣ k) : False := by
  by_cases ha : 17 ≤ a
  · exact HaslerH2OrbitExclusion.forbidden_progression hk he hm.pos hclass ha hd hdk
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat).pow_left t
  have hta := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp
    (hc.dvd_mul_left.mp (show 2^t ∣ m*2^a by simpa only [he] using hdk))
  by_cases h16 : a = 16
  · subst a
    have h8 := HaslerH2OrbitExclusion.necessary_level hk he hm.pos (by decide : 2 ≤ 8)
      (by decide) hd hdk
    have hdiv : 2^256-1 ∣ (2:ℕ)^32768-1 := by decide
    change 1024 ∣ (m*2^16-1).gcd (2^256-1)+1 at h8
    rw [transfer hm.pos (by decide : 0 < 65537) (hclass.of_dvd hdiv)] at h8
    exact (by decide : ¬ (2^(8+2) ∣ (65537*2^(16%2^8)-1).gcd (2^(2^8)-1)+1)) h8
  have h := HaslerPartial.predecessor_dvd_mersenne_of_dyadic_order hd (by omega : t ≤ 15)
  change k-1 ∣ (2:ℕ)^32768-1 at h
  have hle := Nat.le_of_dvd (by decide : 0 < (2:ℕ)^32768-1) h
  have hmle : m ≤ k := he ▸ Nat.le_mul_of_pos_right m (by positivity)
  have hN : 65537 < (2:ℕ)^32768-1 := by decide
  change m % (2^32768-1) = 65537 % (2^32768-1) at hclass
  rw [Nat.mod_eq_of_lt hN] at hclass
  have hm0 : m < (2:ℕ)^32768-1 := by
    by_contra! hge
    have hor : m = 2^32768-1 ∨ m = (2^32768-1)+1 := by omega
    rcases hor with h0 | h1
    · rw [h0,Nat.mod_self] at hclass; contradiction
    · rw [h1,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at hclass; contradiction
  rw [Nat.mod_eq_of_lt hm0] at hclass
  subst m
  exact short_exponents ⟨a,by omega⟩ (he ▸ h)

end HaslerH2OrbitCompletion
#print axioms HaslerH2OrbitCompletion.excluded
