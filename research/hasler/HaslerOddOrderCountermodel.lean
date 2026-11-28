import HaslerH1RootCofactor

namespace HaslerOddOrderCountermodel

open private order_test from HaslerOrderInterface
open private passed from HaslerTwoPeriodsSmall
open Mathlib.Tactic.Primality (powMod)

private def A : ℕ := (2^337-1)/2806537
private def B : ℕ := 13337*2493833

/-- An even candidate with two incomparable odd prime orders at its predecessor. -/
def k : ℕ := ((2^337-1)/2806537)*(13337*2493833)+1

private theorem prime_index {m p : ℕ} (hm : 1<m) (hp : p.Prime) (hd : m∣2^p-1) :
    orderOf (2:ZMod m)=p := by
  apply ((Nat.dvd_prime hp).mp ((order_test m p).mpr hd)).resolve_left
  intro hh
  have hone : m∣1 := (order_test m 1).mp (by rw [hh])
  exact (Nat.ne_of_gt hm) (Nat.eq_one_of_dvd_one hone)

private theorem product_order {m n p q : ℕ} (hc : m.Coprime n) (hpq : p.Coprime q)
    (hm : orderOf (2:ZMod m)=p) (hn : orderOf (2:ZMod n)=q) :
    orderOf (2:ZMod (m*n))=p*q := by
  apply Nat.dvd_antisymm
  · apply (order_test (m*n) (p*q)).mpr
    apply hc.mul_dvd_of_dvd_of_dvd
    · exact (order_test m _).mp (by rw [hm];exact dvd_mul_right p q)
    · exact (order_test n _).mp (by rw [hn];exact dvd_mul_left q p)
  · have h := (order_test (m*n) _).mp (dvd_refl (orderOf (2:ZMod (m*n))))
    apply hpq.mul_dvd_of_dvd_of_dvd
    · rw [←hm]
      exact (order_test m _).mpr ((dvd_mul_right m n).trans h)
    · rw [←hn]
      exact (order_test n _).mpr ((dvd_mul_left n m).trans h)

/-- The predecessor passes with exact order 337 · 1667 and the candidate
is divisible by eight times that order. The factor 149497 of the quadratic
successor fails its period test, so this candidate fails Hasler divisibility. -/
theorem countermodel :
    8*337*1667∣k ∧ orderOf (2:ZMod (k-1))=337*1667 ∧
    (18199∣k-1 ∧ orderOf (2:ZMod 18199)=337) ∧
    (13337∣k-1 ∧ orderOf (2:ZMod 13337)=1667) ∧
    k-1∣2^k-1 ∧ 149497∣k^2+1 ∧ (¬149497∣2^k-1) ∧ ¬k^4-1∣2^k-1 := by
  have hmod : k-1=A*B := Nat.add_sub_cancel (A*B) 1
  have hA : orderOf (2:ZMod A)=337 := prime_index (by decide +kernel)
    (by decide) (by decide +kernel)
  have hB : orderOf (2:ZMod B)=1667 := prime_index (by decide +kernel)
    (by decide) (by decide +kernel)
  have horder : orderOf (2:ZMod (k-1))=337*1667 := by
    rw [hmod]
    exact product_order (by decide +kernel) (by decide) hA hB
  have h8 : 8*337*1667∣k := by decide +kernel
  have hdk : 337*1667∣k := (by decide : 337*1667∣8*337*1667).trans h8
  have hpred := (order_test (k-1) k).mp (by rwa [horder])
  have hq : 149497∣k^2+1 := by decide +kernel
  have hnr : ¬149497∣2^k-1 := fun hh ↦
    (by decide +kernel : powMod 2 k 149497≠1) (passed (by decide : 1<149497) hh)
  exact ⟨h8,horder,⟨by decide +kernel,prime_index (by decide) (by decide) (by decide +kernel)⟩,
    ⟨by decide +kernel,prime_index (by decide) (by decide) (by decide +kernel)⟩,
    hpred,hq,hnr,fun h ↦ hnr (hq.trans (HaslerPartial.square_add_one_dvd_of_divisibility h))⟩

#print axioms countermodel

end HaslerOddOrderCountermodel
