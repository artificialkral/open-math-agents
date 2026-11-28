import HaslerOrderInterface
import Batteries.Tactic.OpenPrivate

namespace HaslerMutualOrder

open private order_test from HaslerOrderInterface

private theorem quadratic {k : ℕ} :
    (k : ZMod (k^2+1))^2 = -1 := by
  have hh := ZMod.natCast_self (k^2+1)
  push_cast at hh
  linear_combination hh

/-- In the quadratic successor, the two neighboring bases and base 2
have the same odd part of their orders, with exact dyadic corrections. -/
theorem eighth_power {k : ℕ} :
    ((k : ZMod (k^2+1))+1)^8 = (2 : ZMod (k^2+1))^4 ∧
    ((k : ZMod (k^2+1))-1)^8 = (2 : ZMod (k^2+1))^4 := by
  have hh := quadratic (k := k)
  have h₁ : ((k : ZMod (k^2+1))+1)^2 = 2*k := by linear_combination hh
  have h₂ : ((k : ZMod (k^2+1))-1)^2 = -(2*k) := by linear_combination hh
  have h₄ : (k : ZMod (k^2+1))^4 = 1 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,hh]; ring
  constructor <;> rw [show (8:ℕ) = 2*4 by decide,pow_mul]
  · rw [h₁,mul_pow,h₄,mul_one]
  · rw [h₂,neg_pow,mul_pow,h₄]; ring

/-- A joint order transfer, without any primality or cyclic-unit-group
assumption on the two moduli. -/
theorem successor_tests {k : ℕ} (h4 : 4 ∣ k) :
    (orderOf (2 : ZMod (k+1)) ∣ k ∧ orderOf (2 : ZMod (k^2+1)) ∣ k) ↔
    (orderOf ((k^2+1 : ℕ) : ZMod (k+1)) ∣ k ∧
      orderOf ((k+1 : ℕ) : ZMod (k^2+1)) ∣ 2*k) := by
  have hlin : ((k : ZMod (k+1))+1) = 0 := by simp
  have hbase : ((k^2+1 : ℕ) : ZMod (k+1)) = 2 := by
    push_cast
    linear_combination ((k : ZMod (k+1))-1)*hlin
  rw [hbase]
  have hsq : ((k : ZMod (k^2+1))+1)^2 = 2*k := by linear_combination quadratic (k := k)
  have hchar : (k : ZMod (k^2+1))^4 = 1 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,quadratic]; ring
  have hkpow : (k : ZMod (k^2+1))^k = 1 := by
    obtain ⟨u,hu⟩ := h4
    conv_lhs => arg 2; rw [hu]
    rw [pow_mul,hchar,one_pow]
  have hpow : ((k+1 : ℕ) : ZMod (k^2+1))^(2*k) = (2 : ZMod (k^2+1))^k := by
    push_cast; rw [pow_mul,hsq,mul_pow,hkpow,mul_one]
  simp only [orderOf_dvd_iff_pow_eq_one,hpow]

/-- For large two-primary order the factor of two between the two orders
is exact. -/
theorem exact_double {k : ℕ} (h : 8 ∣ orderOf (2 : ZMod (k^2+1))) :
    orderOf (((k : ZMod (k^2+1))+1)) = 2 * orderOf (2 : ZMod (k^2+1)) := by
  have H := congrArg orderOf (eighth_power (k := k)).1
  rw [orderOf_pow' _ (by decide : 8 ≠ 0),
    orderOf_pow_of_dvd (by decide : 4 ≠ 0) ((by decide : 4 ∣ 8).trans h)] at H
  generalize orderOf ((k : ZMod (k^2+1))+1) = n at H ⊢
  generalize orderOf (2 : ZMod (k^2+1)) = d at h H ⊢
  rw [← (Nat.mod_modEq n 8).gcd_eq] at H
  have hlt := Nat.mod_lt n (by decide : 0 < 8)
  generalize he : n%8 = b at H hlt
  interval_cases b <;> norm_num [Nat.gcd] at H <;> omega

end HaslerMutualOrder
#print axioms HaslerMutualOrder.eighth_power
#print axioms HaslerMutualOrder.successor_tests
#print axioms HaslerMutualOrder.exact_double
