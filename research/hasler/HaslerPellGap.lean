import HaslerNegativePell

namespace HaslerPellGap
open private order_test from HaslerOrderInterface

/-- The next odd multiple allowed by the negative Pell square class is
at least X(4X²+3). The two neighboring integer squares give the bound. -/
theorem plus {k b : ℕ} (hk : 0<k)
    (hs : IsSquare ((k^2+1)*((2^b)^2+1))) :
    let X := (2:ℕ)^b
    k=X ∨ X*(4*X^2+3)≤k := by
  let X := (2:ℕ)^b
  have hX : 0<X := pow_pos (by decide) _
  obtain ⟨m,⟨u,hu⟩,hb⟩ := HaslerNegativePell.orientation hk hs
  change k=X*m at hb
  change k=X ∨ X*(4*X^2+3)≤k
  by_cases hm : m=1
  · left; simpa [hm] using hb
  right
  obtain ⟨z,hz⟩ := hs
  change (k^2+1)*(X^2+1)=z*z at hz
  let n := k*X+u
  have hupper : (n+1)^2=(k^2+1)*(X^2+1)+(2*u*X^2+u^2+2*u) := by
    dsimp [n]; rw [hb,hu]; ring
  have hu0 : 0<u := by omega
  have hzle : z≤n := by
    by_contra! hh
    have hle := Nat.pow_le_pow_left hh 2
    nlinarith only [hle,hupper,hz,hu0,Nat.zero_le (2*u*X^2),Nat.zero_le (u^2)]
  have hlo : (2*n)^2 + (m+1)*(4*X^2+3) = 4*((k^2+1)*(X^2+1))+(m+1)*m := by
    dsimp [n]; rw [hb,hu]; ring
  have hineq := Nat.pow_le_pow_left hzle 2
  have hprod : (m+1)*(4*X^2+3)≤(m+1)*m := by nlinarith only [hineq,hlo,hz]
  exact hb ▸ Nat.mul_le_mul_left X (Nat.le_of_mul_le_mul_left hprod (Nat.succ_pos m))

/-- Neither sign can match its binary square class in the gap between
the first and third Pell coordinates. -/
theorem both {k b : ℕ} (hk : 1<k) (hke : Even k) (hb : 0<b) (hne : k≠2^b)
    (hsmall : k+3*(2^b)<4*((2^b)^3)) :
    ¬IsSquare ((k^2-1)*(2^(2*b)-1)) ∧ ¬IsSquare ((k^2+1)*((2^b)^2+1)) := by
  constructor
  · intro hs
    exact (Nat.not_le_of_lt hsmall) (((HaslerDyadicSquareClass.even_gap hk hke hb hs).2).resolve_left hne)
  · intro hs
    have hh := (plus (by omega : 0<k) hs).resolve_left hne
    nlinarith only [hh,hsmall,Nat.zero_le ((2:ℕ)^b)]

/-- At the exact dyadic order of a quadratic successor of an even
non-power of two, its square class differs from the highest Fermat layer. -/
theorem quadratic_top {k u : ℕ} (hk : 1<k) (hnon : ¬∃ n : ℕ,k=2^n)
    (he : orderOf (2:ZMod (k^2+1))=2^(u+2)) :
    ¬IsSquare ((k^2+1)*(2^(2^(u+1))+1)) := by
  let X := (2:ℕ)^(2^u)
  have hx : 1<X := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have hx2 : X^2=2^(2^(u+1)) := by dsimp [X]; rw [pow_succ 2 u,pow_mul]
  have hx4 : X^4=2^(2^(u+2)) := by dsimp [X]; rw [pow_add,pow_mul]; rfl
  have hp : k^2+1∣2^(2^(u+2))-1 := (order_test _ _).mp (by rw [he])
  have hgt : 1<X^4 := one_lt_pow₀ hx (by decide)
  rw [←hx4] at hp
  have hl := Nat.le_of_dvd (by omega : 0<X^4-1) hp
  have hkl : k < X^2 := by
    by_contra! hh
    have h := Nat.pow_le_pow_left hh 2
    nlinarith only [h,hl,Nat.sub_add_cancel hgt.le]
  rw [←hx2]
  intro hs
  have hh := (plus (by omega : 0<k) hs).resolve_left (fun h => hnon ⟨2^u,h⟩)
  change X*(4*X^2+3)≤k at hh
  nlinarith only [hh,hkl,hx,Nat.le_mul_of_pos_right (X^2) (by omega : 0<X)]

end HaslerPellGap
#print axioms HaslerPellGap.plus
#print axioms HaslerPellGap.both
#print axioms HaslerPellGap.quadratic_top