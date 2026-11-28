import HaslerCubeOddPart
import Mathlib.Data.Nat.Factorization.Basic

namespace HaslerOddOrderTransfer
open private order_test from HaslerOrderInterface

private theorem reciprocal {G : Type*} [CommMonoid G] {x y : G} (h : x*y=1) :
    orderOf x=orderOf y := by
  have one_way {u v : G} (hv : u*v=1) : orderOf u∣orderOf v := by
    apply orderOf_dvd_of_pow_eq_one
    have hh := congrArg (·^orderOf v) hv
    simpa only [mul_pow,pow_orderOf_eq_one,mul_one,one_pow] using hh
  exact Nat.dvd_antisymm (one_way h) (one_way ((mul_comm y x).trans h))

/-- Exact loss of p-adic order across the dyadic and hth-power parts,
at every divisor of the quartic, including composite moduli. -/
theorem valuation {k a m p e n : ℕ} (hk : 1<k) (hp : p.Prime) (hc : ¬p∣4*a)
    (hf : k=2^a*m^(p^e)) (hn : n∣k^4-1) :
    (orderOf (2:ZMod n)).factorization p =
      (orderOf (m:ZMod n)).factorization p-e := by
  have ha : 0<a := by by_contra! hh; simp [show a=0 by omega] at hc
  have hK : 1<k^4 := one_lt_pow₀ hk (by decide)
  have hn0 : n≠0 := by intro h; subst n; simp at hn; omega
  let : NeZero n := ⟨hn0⟩
  have H : (k:ZMod n)^4=1 := by
    have hmod := (Nat.modEq_of_dvd' (Nat.one_le_pow 4 k hk.le) hn).symm
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hprod : (2:ZMod n)^(4*a)*(m:ZMod n)^(4*p^e)=1 := by
    rw [hf,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,mul_pow,←pow_mul,←pow_mul] at H
    simpa only [mul_comm 4 a,mul_comm 4 (p^e)] using H
  have hpos : 0<4*a := by omega
  have hpos' : 0<4*p^e := Nat.mul_pos (by decide) (pow_pos hp.pos e)
  have hu := IsUnit.mul_iff.mp (show IsUnit ((2:ZMod n)^(4*a)*(m:ZMod n)^(4*p^e)) by rw [hprod]; exact isUnit_one)
  have hA := ((isUnit_pow_iff hpos.ne').mp hu.1).isOfFinOrder.orderOf_pos
  have hM := ((isUnit_pow_iff hpos'.ne').mp hu.2).isOfFinOrder.orderOf_pos
  have eqn := reciprocal hprod
  rw [orderOf_pow' _ hpos.ne',orderOf_pow' _ hpos'.ne'] at eqn
  have h := congrArg (fun r : ℕ => r.factorization p) eqn
  have hp4 : ¬p∣4 := fun hh => hc (hh.trans (dvd_mul_right _ _))
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hA.ne' hpos.ne',Nat.factorization_gcd hM.ne' hpos'.ne'] at h
  have hne := pow_ne_zero e hp.ne_zero
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply,Nat.factorization_eq_zero_of_not_dvd hc,
    Nat.factorization_mul (by decide : (4:ℕ)≠0) hne,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hp4,Nat.factorization_pow_self hp] at h
  omega

/-- In the surviving H2 family with cubic odd part, the test at 3
moves exactly one power higher in the order of its cube root. -/
theorem cubic {k a m n : ℕ} (hk : 1<k) (ha : ¬3∣a) (hf : k=2^a*m^3)
    (hn : n∣k^4-1) :
    3∣orderOf (2:ZMod n) ↔ 9∣orderOf (m:ZMod n) := by
  have hc : ¬3∣4*a := fun h => (Nat.prime_three.dvd_mul.mp h).elim (by decide : ¬3∣4) ha
  have hshape : k=2^a*m^(3^1) := by simpa only [pow_one] using hf
  have hv := valuation hk Nat.prime_three hc hshape hn
  have hN : 1<k^4 := one_lt_pow₀ hk (by decide)
  have hn0 : n≠0 := by intro h; subst n; simp at hn; omega
  let : NeZero n := ⟨hn0⟩
  have hz : (k:ZMod n)^4=1 := by
    have hn' := (Nat.modEq_of_dvd' (Nat.one_le_pow 4 k hk.le) hn).symm
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hn'
  have hu := (isUnit_pow_iff (by decide : 4≠0)).mp (show IsUnit ((k:ZMod n)^4) by rw [hz]; exact isUnit_one)
  rw [hf,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at hu
  have ha0 : a≠0 := by intro h; simp [h] at ha
  have hM := ((isUnit_pow_iff (by decide : 3≠0)).mp (IsUnit.mul_iff.mp hu).2).isOfFinOrder.orderOf_pos
  have hA := ((isUnit_pow_iff ha0).mp (IsUnit.mul_iff.mp hu).1).isOfFinOrder.orderOf_pos
  change 3^1∣orderOf (2:ZMod n) ↔ 3^2∣orderOf (m:ZMod n)
  rw [Nat.prime_three.pow_dvd_iff_le_factorization hA.ne',Nat.prime_three.pow_dvd_iff_le_factorization hM.ne']
  omega


/-- The two successors of H2 force every local order of the cube root
of the odd part to have 3-adic valuation at most one. -/
theorem h2 {k a m t : ℕ} (hk : 1<k) (h4 : 4∣k) (hf : k=2^a*m^3)
    (hd : orderOf (2:ZMod (k-1))=2^t) (hdvd : 2^t∣k)
    (hp : orderOf (2:ZMod (k+1))∣k) (hs : orderOf (2:ZMod (k^2+1))∣k) :
    ∀ n : ℕ, n∣k^4-1 → ¬9∣orderOf (m:ZMod n) := by
  have ha := (HaslerCubeOddPart.h2 hk h4 hf hd hp).1
  have h3 := HaslerInternalSubgroup.predecessor_three hk h4 hd
  have hbad : ¬3∣k := by omega
  have htest := (HaslerOrderInterface.admissible_iff_three_orders hk ((by decide : 2∣4).trans h4)).mpr
    ⟨hd ▸ hdvd,hp,hs⟩
  intro n hn hh
  have H := (cubic hk ha hf hn).mpr hh
  apply hbad
  exact H.trans ((order_test n k).mpr (hn.trans htest))

end HaslerOddOrderTransfer
#print axioms HaslerOddOrderTransfer.valuation
#print axioms HaslerOddOrderTransfer.cubic
#print axioms HaslerOddOrderTransfer.h2