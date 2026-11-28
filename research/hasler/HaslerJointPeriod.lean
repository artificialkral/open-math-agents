import HaslerMergedComplement
import HaslerOrderInterface

namespace HaslerJointPeriod

open private split_square order_test from HaslerOrderInterface

/-- A period common to the three Hasler moduli constrains the odd cofactor
through Euclidean division by 4a. The period need not be dyadic. -/
theorem bound {k a m D : ℕ} (ha : 0 < a) (hm : 1 < m) (ho : Odd m)
    (he : k = 2^a*m) (hD : 0 < D)
    (h₁ : orderOf (2 : ZMod (k-1)) ∣ D) (h₂ : orderOf (2 : ZMod (k+1)) ∣ D)
    (h₃ : orderOf (2 : ZMod (k^2+1)) ∣ D) :
    k^4-1 + 2^(D%(4*a)) ≤ (m^4)^(D/(4*a)) := by
  have htwo : 2 ∣ k := he ▸ (dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _)
  have hpk : 1 < k := by
    rw [he]; exact one_lt_mul_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hm
  have h4 : k^4-1 ∣ 2^D-1 := by
    rw [show k^4 = (k^2)^2 by ring,
      split_square (Nat.one_le_pow 2 k hpk.le) (htwo.trans (dvd_pow_self k (by decide : 2 ≠ 0))),
      split_square hpk.le htwo]
    exact ⟨⟨(order_test _ _).mp h₁,(order_test _ _).mp h₂⟩,(order_test _ _).mp h₃⟩
  have hf : k^4 = 2^(4*a)*m^4 := by rw [he,mul_pow,← pow_mul, mul_comm a 4]
  have hm4 : 1 < m^4 := one_lt_pow₀ hm (by decide)
  have hk4 := one_lt_pow₀ hpk (by decide : 4 ≠ 0)
  have hlarge : (2:ℕ)^(4*a) < k^4 := by
    rw [hf]; simpa using Nat.mul_lt_mul_of_pos_left hm4 (by positivity : 0 < (2:ℕ)^(4*a))
  have hle := Nat.le_of_dvd (by have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hD.ne'; omega : 0 < 2^D-1) h4
  have hex : 4*a < D := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).lt_iff_lt.mp (by omega)
  exact HaslerPartial.h2_exponent_quotient_gap hk4 hf hm4 ho.pow
    (Nat.div_pos hex.le (by omega)) (Nat.mod_lt _ (by omega)) (Nat.div_add_mod _ _).symm h4

/-- If the quotient by the predecessor contains both successors, the bound
holds already at the predecessor period itself. -/
theorem absorbed {k a m t C : ℕ} (ha : 0 < a) (hm : 1 < m) (ho : Odd m)
    (he : k = 2^a*m) (hd : orderOf (2 : ZMod (k-1)) = 2^t)
    (hC : 2^(2^t)-1 = (k-1)*C) (hB : (k+1)*(k^2+1) ∣ C) :
    k^4-1 + 2^(2^t%(4*a)) ≤ (m^4)^(2^t/(4*a)) := by
  have hh : (k+1)*(k^2+1) ∣ 2^(2^t)-1 := hC ▸ hB.trans (dvd_mul_left _ _)
  exact bound ha hm ho he (by positivity) (hd ▸ dvd_refl _)
    ((order_test _ _).mpr ((dvd_mul_right _ _).trans hh))
    ((order_test _ _).mpr ((dvd_mul_left _ _).trans hh))

end HaslerJointPeriod
#print axioms HaslerJointPeriod.bound
#print axioms HaslerJointPeriod.absorbed
