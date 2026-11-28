import HaslerOrderInterface
import Batteries.Tactic.OpenPrivate

namespace HaslerRootCofactor

open private order_test from HaslerOrderInterface

/-- A whole prime-power block in the predecessor of the root is bounded by
the complementary factor and the power, independently of the prime. -/
theorem root_cofactor {s r j q e : ℕ} (hs : 1 < s) (hj : 0 < j)
    (hq : q.Prime) (he : 0 < e) (hr : s-1 = r*q^e)
    (h : (s^j)^4-1 ∣ 2^(s^j)-1) : q^e ∣ 2^((r+1)^j)-1 := by
  have hbase : q^e ∣ s-1 := hr ▸ dvd_mul_left _ _
  have hblock := hbase.trans ((Nat.sub_one_dvd_pow_sub_one s j).trans
    (Nat.sub_one_dvd_pow_sub_one (s^j) 4))
  have hbig := hblock.trans h
  let d := orderOf (2 : ZMod (q^e))
  have hdq : d ∣ q-1 := (order_test _ _).mpr
    (HaslerPartial.hasler_prime_power_fermat (one_lt_pow₀ hs hj.ne') hq he hblock h)
  have hq1 := Nat.modEq_of_dvd' hq.pos hdq
  have hcon : r+1 ≡ s [MOD d] := by
    rw [show s = r*q^e+1 by omega]
    simpa using ((hq1.pow e).mul_left r).add_right 1
  apply (order_test _ _).mp
  exact Nat.modEq_zero_iff_dvd.mp ((hcon.pow j).trans
    (Nat.modEq_zero_iff_dvd.mpr ((order_test _ _).mpr hbig)))

/-- In particular, an admissible square with prime-power root predecessor
is necessarily 16. This includes repeated prime factors. -/
theorem classify_square {s q e : ℕ} (hs : 1 < s) (hq : q.Prime) (he : 0 < e)
    (hr : s-1 = q^e) (h : (s^2)^4-1 ∣ 2^(s^2)-1) : s^2 = 16 := by
  have hd := root_cofactor hs (by decide : 0 < 2) hq he (r := 1) (by simpa using hr) h
  change q^e ∣ 15 at hd
  have hb := Nat.le_of_dvd (by decide : 0 < 15) hd
  have hv : s ≤ 16 := by omega
  have hneq : s ≠ 16 := by
    rintro rfl
    have heq : q^e = 15 := hr.symm
    have h3 : 3 ∣ q := Nat.prime_three.dvd_of_dvd_pow (heq ▸ (by decide : 3 ∣ 15))
    have h5 : 5 ∣ q := (by decide : Nat.Prime 5).dvd_of_dvd_pow (heq ▸ (by decide : 5 ∣ 15))
    exact (by decide : (3:ℕ) ≠ 5) (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3).trans
      ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5).symm)
  have hsd : s-1 ∣ 15 := hr ▸ hd
  interval_cases s <;> first | rfl | omega

end HaslerRootCofactor
#print axioms HaslerRootCofactor.root_cofactor
#print axioms HaslerRootCofactor.classify_square
