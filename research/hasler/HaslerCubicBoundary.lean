import HaslerOrderInterface
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.PowMod

namespace HaslerCubicBoundary
open private order_test from HaslerOrderInterface

private theorem half_period : (2:ZMod 42007935)^32≠1 := by reduce_mod_char; decide
private theorem predecessor_period : (2:ZMod 42007935)^64=1 := by reduce_mod_char
private theorem linear_period : (2:ZMod 42007937)^42007936=1 := by reduce_mod_char
private theorem quartic_period :
    (2:ZMod 3114048516137308117524300169215)^16590174704240636096=1 := by reduce_mod_char
private theorem forbidden_period : (2:ZMod 53)^42007936≠1 := by reduce_mod_char; decide

/-- Even checking cubic order obstructions at every divisor of the
quartic misses this dyadic-predecessor candidate. Its linear successor
passes, but the prime 53 in its quadratic successor fails the test. -/
theorem candidate :
    let k : ℕ := 42007936
    orderOf (2:ZMod (k-1))=64 ∧ 64∣k ∧ orderOf (2:ZMod (k+1))∣k ∧
    (∀ d : ℕ, d∣k^4-1 → ¬3∣orderOf (2:ZMod d)) ∧
    53∣k^2+1 ∧ ¬orderOf (2:ZMod 53)∣k := by
  let k : ℕ := 42007936
  have h64 := orderOf_dvd_of_pow_eq_one predecessor_period
  have h32 : ¬orderOf (2:ZMod 42007935) ∣ 32 := fun h => half_period (orderOf_dvd_iff_pow_eq_one.mp h)
  have hp : orderOf (2:ZMod (k-1))=64 :=
    orderOf_eq_prime_pow (p:=2) (n:=5) (fun h => h32 (orderOf_dvd_of_pow_eq_one h))
      (orderOf_dvd_iff_pow_eq_one.mp h64)
  refine ⟨hp,by decide,orderOf_dvd_of_pow_eq_one linear_period,?_,
    by decide,fun h => forbidden_period (orderOf_dvd_iff_pow_eq_one.mp h)⟩
  let E : ℕ := 16590174704240636096
  intro d hd h3
  rw [show k^4-1=3114048516137308117524300169215 by decide] at hd
  let f := ZMod.castHom hd (ZMod d)
  have hlocal : (2:ZMod d)^16590174704240636096=1 := by
    simpa only [map_pow,map_ofNat,map_one] using congrArg f quartic_period
  have hl := h3.trans (orderOf_dvd_of_pow_eq_one hlocal)
  exact (by decide : ¬3∣E) hl

end HaslerCubicBoundary
#print axioms HaslerCubicBoundary.candidate