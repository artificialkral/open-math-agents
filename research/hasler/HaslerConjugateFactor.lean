import HaslerAurifeuilleOrder
import Batteries.Tactic.OpenPrivate

namespace HaslerConjugateFactor

/-- Both Aurifeuillean factors have the full period, also for composite index L. -/
private theorem plus_order {b L Q : ℕ} (hb : 2 ≤ b) (hL : L = 2*b+1)
    (hQ : Q = 2*2^b*(2^b+1)+1) :
    Q ∣ 2^(2*L)+1 ∧ orderOf (2 : ZMod Q) = 4*L := by
  let y := (2:ℕ)^b
  have hy : 4 ≤ y := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
  have hfac : Q ∣ 2^(2*L)+1 := by
    refine ⟨2*y*(y-1)+1,?_⟩
    rw [hL,show 2*(2*b+1)=b*4+2 by ring,pow_add,pow_mul,hQ]
    change y^4*2^2+1 = (2*y*(y+1)+1)*(2*y*(y-1)+1)
    have h1 : y-1+1 = y := by omega
    generalize y-1 = z at h1 ⊢
    rw [←h1]; ring
  refine ⟨hfac,?_⟩
  rw [show 4*L=2*(2*L) by ring]
  apply HaslerAurifeuilleOrder.full_period (by omega) hfac
  have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2*L/3 ≤ 2*b)
  rw [mul_comm 2 b,pow_mul] at hle
  change 2^(2*L/3) ≤ y^2 at hle
  change Q=2*y*(y+1)+1 at hQ
  nlinarith

/-- At an odd multiple of L, one of the two factors at L divides the
positive-sign factor at the larger index. The sign is selected modulo four. -/
theorem inherited {b L j : ℕ} (hb : 2 ≤ b) (hL : L = 2*b+1) :
    ∃ Q : ℕ, Q ∣ 2^(2*L)+1 ∧ orderOf (2 : ZMod Q) = 4*L ∧
      Q ∣ 2^(L*(2*j+1))+2^(b+1+L*j)+1 := by
  let y := (2:ℕ)^b
  let P := 2*y*(y+1)+1
  let M := 2*y*(y-1)+1
  have hp := plus_order hb hL (Q := P) rfl
  have hm := HaslerAurifeuilleOrder.exact_order hb hL (Q := M) rfl
  have hcalc (Q : ℕ)
      (hf : Q ∣ 2^(2*L)+1)
      (hsign : let z := (2 : ZMod Q)^L; let a := (2 : ZMod Q)^(b+1)
               (z+1+a=0 ∧ (j%4=0 ∨ j%4=3)) ∨ (z+1-a=0 ∧ (j%4=1 ∨ j%4=2))) :
      Q ∣ 2^(L*(2*j+1))+2^(b+1+L*j)+1 := by
    let z := (2 : ZMod Q)^L
    let a := (2 : ZMod Q)^(b+1)
    have h2 : z^2 = -1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hf
      push_cast at hz
      rw [mul_comm 2 L,pow_mul] at hz
      dsimp [z]; linear_combination hz
    have h4 : z^4 = 1 := by linear_combination (z^2-1)*h2
    have hj : z^j = z^(j%4) := pow_eq_pow_of_modEq (Nat.mod_modEq j 4).symm h4
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [pow_mul,pow_succ,pow_mul z 2 j,pow_add,pow_mul]
    change (z^2)^j*z + a*z^j+1 = 0
    rw [←pow_mul,mul_comm 2 j,pow_mul,hj]
    change (z+1+a=0 ∧ _) ∨ (z+1-a=0 ∧ _) at hsign
    rcases hsign with ⟨h,r|r⟩ | ⟨h,r|r⟩
    · rw [r]; simp only [pow_zero,one_pow,one_mul,mul_one]; linear_combination h
    · rw [r]; linear_combination (z^5-z^3+z+1+a*z)*h2 - z*h
    · rw [r]; simp only [pow_one]; linear_combination (z+1)*h2 - z*h
    · rw [r]; linear_combination (z^3-z+a)*h2 + h
  have hy : 1 ≤ y := Nat.one_le_pow _ _ (by decide)
  by_cases hs : j%4=0 ∨ j%4=3
  · refine ⟨P,hp.1,hp.2,hcalc P hp.1 (Or.inl ⟨?_,hs⟩)⟩
    have h := ZMod.natCast_self P
    conv_lhs at h => arg 1; change 2*y*(y+1)+1
    push_cast at h
    rw [hL,pow_succ,mul_comm 2 b,pow_mul,pow_succ]
    dsimp [y] at h; push_cast at h; linear_combination h
  · refine ⟨M,hm.1,hm.2,hcalc M hm.1 (Or.inr ⟨?_,by omega⟩)⟩
    have h := ZMod.natCast_self M
    conv_lhs at h => arg 1; change 2*y*(y-1)+1
    push_cast [Nat.cast_sub hy] at h
    rw [hL,pow_succ,mul_comm 2 b,pow_mul,pow_succ]
    dsimp [y] at h; push_cast at h; linear_combination h

end HaslerConjugateFactor
#print axioms HaslerConjugateFactor.inherited
