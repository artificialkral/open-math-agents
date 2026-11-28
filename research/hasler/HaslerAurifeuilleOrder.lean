import HaslerOrderInterface

namespace HaslerAurifeuilleOrder

/-- A large divisor of a Fermat-type binomial has full order. An odd
proper index would already give a negative power at an exponent ≤ n/3. -/
theorem full_period {N n : ℕ} (hn : 0 < n) (hd : N ∣ 2^n+1)
    (hlarge : 2^(n/3)+1 < N) : orderOf (2 : ZMod N)=2*n := by
  have hN : 2 < N := by have := Nat.one_le_pow (n/3) 2 (by decide); omega
  have hminus : (-1:ZMod N) ≠ 1 := by
    intro he
    have hz : (2:ZMod N)=0 := by linear_combination -he
    exact Nat.not_le_of_lt hN (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 N).mp hz))
  have h := (ZMod.natCast_eq_zero_iff _ N).mpr hd
  push_cast at h
  have hx : (2:ZMod N)^n = -1 := by linear_combination h
  let d := orderOf (2:ZMod N)
  have hper : d ∣ 2*n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,hx]; ring
  have hnp : ¬ d ∣ n := fun hall => hminus (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hall))
  have hdpos := Nat.pos_of_dvd_of_pos hper (by omega : 0 < 2*n)
  obtain ⟨w,hw⟩ := hper
  have hodd : w%2=1 := by
    by_contra hbad
    have hh : w = 2*(w/2) := by omega
    have hmul := congrArg (d*·) hh
    rw [← hw] at hmul
    apply hnp
    exact ⟨w/2,by nlinarith only [hmul]⟩
  have hpar := congrArg (·%2) hw
  simp only [Nat.mul_mod_right,Nat.mul_mod d w,hodd,mul_one,Nat.mod_mod] at hpar
  have hd2 : d = 2*(d/2) := by omega
  have hrw : n = d/2*w := by
    have hh := congrArg (·*w) hd2
    rw [← hw] at hh
    nlinarith only [hh]
  by_cases hw1 : w=1
  · simpa [hw1] using hw.symm
  have h3 : 3 ≤ w := by omega
  let r := d/2
  have h3r : r ≤ n/3 := by
    have hh := Nat.mul_le_mul_left r h3
    change r*3 ≤ d/2*w at hh
    omega
  let y := (2:ZMod N)^r
  have hy : y^2=1 := by
    dsimp [y,r]; rw [← pow_mul,mul_comm,← hd2]; exact pow_orderOf_eq_one _
  have hym : y^w = -1 := by dsimp [y,r]; rwa [← pow_mul,← hrw]
  have hy1 : y = -1 := by
    have hh : w=2*(w/2)+1 := by omega
    rw [hh,pow_succ,pow_mul,hy,one_pow,one_mul] at hym
    exact hym
  have hdiv : N ∣ 2^r+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change y+1 = 0
    rw [hy1]; ring
  have hle := Nat.le_of_dvd (by positivity : 0 < 2^r+1) hdiv
  have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h3r
  omega

/-- The smaller Aurifeuillean factor already has the full order 4L,
without any restriction on the prime factors of L. -/
theorem exact_order {b L Q : ℕ} (hb : 2 ≤ b) (hL : L=2*b+1)
    (hQ : Q=2*2^b*(2^b-1)+1) :
    Q ∣ 2^(2*L)+1 ∧ orderOf (2 : ZMod Q)=4*L := by
  let y := (2:ℕ)^b
  have hy : 4 ≤ y := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
  change Q=2*y*(y-1)+1 at hQ
  have hy1 : y-1+1=y := by omega
  have hf : (2:ℕ)^(2*L) = 4*y^4 := by
    rw [hL,show 2*(2*b+1)=b*4+2 by ring,pow_add,pow_mul]
    dsimp [y]; ring
  have hfac : Q ∣ 2^(2*L)+1 := by
    refine ⟨2*y*(y+1)+1,?_⟩
    rw [hf,hQ]; generalize y-1=j at hy1 ⊢; rw [← hy1]; ring
  refine ⟨hfac,?_⟩
  rw [show 4*L=2*(2*L) by ring]
  apply full_period (by omega) hfac
  have hindex : 2*L/3 ≤ 2*b := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hindex
  rw [mul_comm 2 b,pow_mul] at hpow
  change 2^(2*L/3) ≤ y^2 at hpow
  have hpos : 0 < y*(y-2) := Nat.mul_pos (by omega) (by omega)
  have h2 : y-2+2=y := by omega
  have h3 : y-1=y-2+1 := by omega
  rw [h3] at hQ
  generalize y-2=j at h2 hQ hpos
  rw [← h2] at hQ hpos hpow
  nlinarith only [hQ,hpos,hpow]

end HaslerAurifeuilleOrder
#print axioms HaslerAurifeuilleOrder.full_period
#print axioms HaslerAurifeuilleOrder.exact_order
