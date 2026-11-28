import HaslerLocalOrderShape
import HaslerLayerGrowth
import HaslerLayerRootNorm

namespace HaslerOrderInequality

/-- Turn a height estimate for the integral simultaneous-root obstruction
into a lower bound for each individual passing local order. -/
theorem from_height {u n k q C : ℕ} (hk : 1 < k) (hn : 0 < n) (hq : q.Prime)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1))
    (hD : 2^u*2^n ∣ k) (hqs : q ∣ (k+1)*(k^2+1)) (hpass : orderOf (2 : ZMod q) ∣ k)
    (hheight : ∀ a b : ℕ, 0 < a →
      (2 : ZMod q)^b*((2 : ZMod q)^(2^u))^a=1 → q ≤ 2^(C*(a+b+1))) :
    u*2^u < (3*C)*orderOf (2 : ZMod q) := by
  obtain ⟨a,b,ha,hba,he⟩ := HaslerLocalOrderShape.coordinates hk hn hq hc hD hqs hpass
  let d := orderOf (2 : ZMod q)
  have ha' : 2^u ≤ a*2^u := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2^u) (show 1 ≤ a from ha)
  let : Fact q.Prime := ⟨hq⟩
  have hf : (2 : ZMod q)^d=1 := pow_orderOf_eq_one _
  have hpos : 0<d := Nat.pos_of_dvd_of_pos hpass (by omega : 0<k)
  have hnz : (2 : ZMod q) ≠ 0 := by
    rintro hh
    rw [hh,zero_pow hpos.ne'] at hf
    exact zero_ne_one hf
  have hp := hq.two_le
  have hloc := Nat.le_of_dvd (by omega : 0 < q-1) (ZMod.orderOf_dvd_card_sub_one hnz)
  have hx : (2 : ZMod q)^b*((2 : ZMod q)^(2^u))^a=1 := by
    rw [←pow_mul,←pow_add,show b+2^u*a=orderOf (2 : ZMod q) by rw [he]; ring]
    exact hf
  have hQ := hheight a b ha hx
  have huu := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (show (2:ℕ)^u < 2^(C*(a+b+1)) from lt_of_lt_of_le (by omega) hQ)
  have hv : 0 < (2:ℕ)^u := by positivity
  calc
    u*2^u < (C*(a+b+1))*2^u := Nat.mul_lt_mul_of_pos_right huu hv
    _ ≤ (C*(3*a))*2^u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = (3*C)*(a*2^u) := by ring
    _ ≤ (3*C)*orderOf (2 : ZMod q) := Nat.mul_le_mul_left (3*C) (by omega)


/-- Explicit lower bound on the order at every passing prime, with the
strip H=2^n allowed to vary. -/
theorem explicit_lower {u n k q : ℕ} (hk : 1 < k) (hn : 2 ≤ n) (hq : q.Prime)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1))
    (hD : 2^u*2^n ∣ k) (hqs : q ∣ (k+1)*(k^2+1)) (hpass : orderOf (2 : ZMod q) ∣ k) :
    u*2^u < (9*(2^n-1))*orderOf (2 : ZMod q) := by
  have hH : 4 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  have h4 := pow_dvd_pow (2:ℕ) hn
  have h := from_height (C := 3*(2^n-1)) hk (by omega : 0<n) hq hc hD hqs hpass (by
    intro a b ha hx
    apply HaslerLayerRootNorm.affine_bound (x := (2:ℕ)^(2^u)) hH h4 ha hk (Nat.one_le_pow _ _ (by decide))
      (by simpa only [←pow_mul] using hc) _ hqs
    push_cast
    exact hx)
  simpa only [←Nat.mul_assoc] using h

open private order_test from HaslerOrderInterface

/-- Below the explicit bound, a divisor of k cannot supply any factor
of either successor, even if the shorter exponent has odd prime factors. -/
theorem coprime_short_exponent {u n k E : ℕ} (hk : 1 < k) (hn : 2 ≤ n)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (he : E ∣ k) (hsize : (9*(2^n-1))*E ≤ u*2^u) :
    ((k+1)*(k^2+1)).Coprime (2^E-1) := by
  by_contra hh
  obtain ⟨q,hq,hqs,hqE⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have horder := (order_test _ _).mpr hqE
  have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos he (by omega : 0 < k)) horder
  have hl := explicit_lower hk hn hq hc hD hqs (horder.trans he)
  exact (not_lt_of_ge hsize) (hl.trans_le (Nat.mul_le_mul_left _ hle))

/-- When the shortened exponent retains the predecessor period the
surviving gcd with k^4−1 is precisely k−1. -/
theorem exact_short_gcd {u n k E : ℕ} (hk : 1 < k) (hn : 2 ≤ n)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (he : E ∣ k) (hDE : 2^u*2^n ∣ E) (hsize : (9*(2^n-1))*E ≤ u*2^u) :
    (k^4-1).gcd (2^E-1) = k-1 := by
  have hcop := coprime_short_exponent hk hn hc hD he hsize
  have hf : k^4-1 = ((k+1)*(k^2+1))*(k-1) := by
    apply Nat.sub_eq_of_eq_add
    have h := Nat.sub_add_cancel hk.le
    generalize k-1=z at *; rw [←h]; ring
  obtain ⟨e,he'⟩ := hDE
  have hpred : k-1 ∣ 2^E-1 := by
    rw [he',pow_mul]
    exact (hc ▸ dvd_mul_right _ _).trans (Nat.sub_one_dvd_pow_sub_one _ _)
  rw [hf,hcop.gcd_mul_left_cancel, Nat.gcd_eq_left hpred]

/-- Improved mixed-order bound from the separated affine coordinates
and the height estimate whose leading term is independent of H. -/
theorem refined_lower {u n k q : ℕ} (hk : 1 < k) (hu : 2 ≤ u) (hn : 2 ≤ n) (hq : q.Prime)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1))
    (hD : 2^u*2^n ∣ k) (hqs : q ∣ (k+1)*(k^2+1)) (hpass : orderOf (2 : ZMod q) ∣ k) :
    4*(u*2^u) < (2^n+19)*orderOf (2 : ZMod q) + 12*(2^n-1)*2^u := by
  let H := (2:ℕ)^n
  let v := (2:ℕ)^u
  let d := orderOf (2 : ZMod q)
  have hH : 4 ≤ H := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  have h4 : 4 ∣ H := pow_dvd_pow 2 hn
  obtain ⟨a,b,ha,hb,he⟩ := HaslerLocalOrderShape.separated_coordinates hk hu (by omega : 0<n) hq hc hD hqs hpass
  change d = a*v+b at he
  let : Fact q.Prime := ⟨hq⟩
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hpass (by omega : 0<k)
  have full : (2 : ZMod q)^d=1 := pow_orderOf_eq_one _
  have hnz : (2 : ZMod q) ≠ 0 := by
    rintro hz
    rw [hz,zero_pow hdpos.ne'] at full
    exact zero_ne_one full
  have hper : (2 : ZMod q)^b*((2 : ZMod q)^v)^a=1 := by
    rw [←pow_mul,←pow_add,show b+v*a=d by rw [he]; ring]
    exact full
  have hQ := HaslerLayerRootNorm.affine_bound_sharp (x := (2:ℕ)^v) hH h4 ha hk (Nat.one_le_pow _ _ (by decide))
    (by simpa only [v,H,←pow_mul] using hc) (by push_cast; exact hper) hqs
  have hp := hq.two_le
  have hle : d ≤ q-1 := Nat.le_of_dvd (by omega : 0 < q-1) (ZMod.orderOf_dvd_card_sub_one hnz)
  have hmul : v ≤ a*v := by simpa only [one_mul] using Nat.mul_le_mul_right v (show 1 ≤ a from ha)
  have hindex := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (lt_of_lt_of_le (show (2:ℕ)^u < q by change v<q; omega) hQ)
  have hcut := Nat.mul_le_mul_left (H-1) hb
  have hbase : 4*u < (H-1+20)*a + 12*(H-1) := by
    calc
      4*u < 4*(3*(H-1)*(b+1)+5*a) := by omega
      _ = (H-1)*(12*b)+20*a+12*(H-1) := by ring
      _ ≤ (H-1)*a+20*a+12*(H-1) := by omega
      _ = _ := by ring
  have hv : 0<v := by dsimp [v]; positivity
  change 4*(u*v) < (H+19)*d+12*(H-1)*v
  calc
    4*(u*v) = (4*u)*v := by ring
    _ < ((H-1+20)*a+12*(H-1))*v := Nat.mul_lt_mul_of_pos_right hbase hv
    _ = (H+19)*(a*v)+12*(H-1)*v := by rw [show H-1+20=H+19 by omega]; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega : a*v≤d)) _

end HaslerOrderInequality
#print axioms HaslerOrderInequality.from_height

#print axioms HaslerOrderInequality.explicit_lower
#print axioms HaslerOrderInequality.coprime_short_exponent
#print axioms HaslerOrderInequality.exact_short_gcd

#print axioms HaslerOrderInequality.refined_lower
