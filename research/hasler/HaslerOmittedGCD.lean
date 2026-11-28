import HaslerFermatLinearGap

namespace HaslerOmittedGCD

open private local_layer from HaslerFermatOrderLayer
open private order_test from HaslerOrderInterface

open private derivative from HaslerFermatLinearGap

private theorem residue {k x b d : ℕ} (hk : 1 < k) (hx : 1 < x)
    (hC : x^(2*b)-1 = (k-1)*(x+1)) (hd : d ∣ x+1) :
    (k : ZMod d) = 1-2*b := by
  apply derivative hk hx hC
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem gcd_by_common_divisors {a b c : ℕ}
    (h : ∀ d : ℕ, d ∣ c → (d ∣ a ↔ d ∣ b)) : a.gcd c = b.gcd c := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((h _ (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd ((h _ (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)

private theorem predecessor_coprime {k : ℕ} (hk : 1 < k) (h2 : 2 ∣ k) (j : ℕ) :
    (k-1).Coprime (k^j+1) := by
  by_contra hc
  obtain ⟨q,hq,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have he := (Nat.modEq_of_dvd' hk.le ha).pow j
  have he2 : 2 ≡ k^j+1 [MOD q] := by simpa using he.add_right 1
  have hq2 := Nat.modEq_zero_iff_dvd.mp (he2.trans (Nat.modEq_zero_iff_dvd.mpr hb))
  have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
  subst q
  omega

/-- Exact old-order parts of the two successors, with the entire prime-power
multiplicities retained. This evaluation works for an arbitrary even exponent. -/
theorem successor_gcds {k x b : ℕ} (hk : 1 < k) (h2 : 2 ∣ k) (hx : 1 < x)
    (hb : 0 < b) (hC : x^(2*b)-1 = (k-1)*(x+1)) :
    (k+1).gcd (x^(2*b)-1) = (2*b-2).gcd (x+1) ∧
    (k^2+1).gcd (x^(2*b)-1) = ((2*b-1)^2+1).gcd (x+1) := by
  have hl : (k-1).Coprime (k+1) := by simpa using predecessor_coprime hk h2 1
  have hq := predecessor_coprime hk h2 2
  rw [hC,Nat.Coprime.gcd_mul_left_cancel_right _ hl,Nat.Coprime.gcd_mul_left_cancel_right _ hq]
  constructor <;> apply gcd_by_common_divisors <;> intro d hd
  · have h := residue hk hx hC hd
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub (by omega : 2 ≤ 2*b)]
    rw [h]
    constructor <;> intro h0 <;> linear_combination -h0
  · have h := residue hk hx hC hd
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2*b)]
    rw [h]
    have he : (1-2*(b : ZMod d))^2 = (2*b-1)^2 := by ring
    rw [he]


#print axioms successor_gcds
end HaslerOmittedGCD