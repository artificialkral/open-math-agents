import HaslerSparseDyadic
import HaslerSparseSuccessors
import HaslerLocalOrderShape

namespace HaslerSuccessorGrowth

open private order_test from HaslerOrderInterface

/-- Explicit order bound for each successor, with j=1 for the
linear successor and j=2 for the quadratic one. -/
theorem single {u n k q j : ℕ} (hk : 1 < k) (hu : 2 ≤ u) (hn : 2 ≤ n) (hq : q.Prime)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1))
    (hD : 2^u*2^n ∣ k) (hj : j=1 ∨ j=2) (hqs : q ∣ k^j+1) (hpass : orderOf (2 : ZMod q) ∣ k) :
    12*u*2^u < (j*2^n+12*(j+1))*orderOf (2 : ZMod q) := by
  let d := orderOf (2 : ZMod q)
  let v := (2:ℕ)^u
  let H := (2:ℕ)^n
  have hH : 4 ≤ H := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hpass (by omega : 0<k)
  change 12*u*v < (j*H+12*(j+1))*d
  by_cases hex : ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p ∣ d
  · obtain ⟨a,b,ha,hb,hgap,he⟩ :=
      HaslerLocalOrderShape.positive_shift hk hu (by omega : 0<n) hc hD hpass hex
    change d=a*v+b at he
    have full : (2 : ZMod q)^d = 1 := pow_orderOf_eq_one _
    have hper : (2 : ZMod q)^b*((2 : ZMod q)^v)^a=1 := by
      rw [←pow_mul,←pow_add,show b+v*a=d by rw [he]; ring]
      exact full
    obtain ⟨hlin,hsq⟩ := HaslerSparseSuccessors.separate (x := (2:ℕ)^v) (by omega : 2 ≤ H) ha hb hk
      (Nat.one_le_pow _ _ (by decide)) (by simpa only [v,H,←pow_mul] using hc) (by push_cast; exact hper)
    have hbound : q ≤ 2^(j*H*b+(j+1)*a) := by
      rcases hj with rfl | rfl
      · simpa only [one_mul,show 1+1=2 by decide] using hlin (by simpa only [pow_one] using hqs)
      · exact hsq hqs
    let : Fact q.Prime := ⟨hq⟩
    have h2 : (2 : ZMod q) ≠ 0 := by
      rintro hz; rw [hz,zero_pow hdpos.ne'] at full; exact zero_ne_one full
    have hp := hq.two_le
    have hdle : d ≤ q-1 := Nat.le_of_dvd (by omega : 0 < q-1) (ZMod.orderOf_dvd_card_sub_one h2)
    have hvle : v ≤ a*v := by
      simpa only [one_mul] using Nat.mul_le_mul_right v (show 1 ≤ a from ha)
    have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (lt_of_lt_of_le (show (2:ℕ)^u < q by change v<q; omega) hbound)
    have hi : 12*u < (j*H+12*(j+1))*a := calc
      12*u < 12*(j*H*b+(j+1)*a) := Nat.mul_lt_mul_of_pos_left hlog (by decide)
      _ = (j*H)*(12*b)+(12*(j+1))*a := by ring
      _ ≤ (j*H)*a+(12*(j+1))*a := Nat.add_le_add_right (Nat.mul_le_mul_left _ hgap) _
      _ = _ := by ring
    calc
      12*u*v < ((j*H+12*(j+1))*a)*v := Nat.mul_lt_mul_of_pos_right hi (pow_pos (by decide) _)
      _ = (j*H+12*(j+1))*(a*v) := Nat.mul_assoc _ _ _
      _ ≤ (j*H+12*(j+1))*d := Nat.mul_le_mul_left _ (by omega)
  · have he := Nat.eq_prime_pow_of_unique_prime_dvd hdpos.ne' (p := 2)
      (by intro p hp hpd; by_contra hne; exact hex ⟨p,hp,hne,hpd⟩)
    have hlow := HaslerSparseDyadic.single hk hu hn hc hD hq hj hqs he
    change 2*u*v < (j+1)*d at hlow
    calc
      12*u*v = 6*(2*u*v) := by ring
      _ < 6*((j+1)*d) := Nat.mul_lt_mul_of_pos_left hlow (by decide)
      _ = (6*(j+1))*d := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right d (by omega)

/-- A common lower bound for the linear and quadratic successors. -/
theorem lower {u n k q : ℕ} (hk : 1 < k) (hu : 2 ≤ u) (hn : 2 ≤ n) (hq : q.Prime)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1))
    (hD : 2^u*2^n ∣ k) (hqs : q ∣ (k+1)*(k^2+1)) (hpass : orderOf (2 : ZMod q) ∣ k) :
    6*u*2^u < (2^n+18)*orderOf (2 : ZMod q) := by
  let d := orderOf (2 : ZMod q)
  let H := (2:ℕ)^n
  have hh : 12*u*2^u < (2*(H+18))*d := by
    rcases hq.dvd_mul.mp hqs with hl | hr
    · have h := single hk hu hn hq hc hD (j := 1) (Or.inl rfl) (by simpa only [pow_one] using hl) hpass
      exact h.trans_le (Nat.mul_le_mul_right d (by dsimp [H]; omega))
    · have h := single hk hu hn hq hc hD (j := 2) (Or.inr rfl) hr hpass
      exact h.trans_le (Nat.mul_le_mul_right d (by dsimp [H]; omega))
  rw [show 12*u*2^u=2*(6*u*2^u) by ring,Nat.mul_assoc 2 (H+18) d] at hh
  exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp hh

/-- A shortened exponent preserves exactly k−1 in the full gcd if it
contains the predecessor period, divides k, and lies in the stated range. -/
theorem short_gcd {k u n E : ℕ} (hk : 1 < k) (hu : 2 ≤ u) (hn : 2 ≤ n)
    (hc : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hd : 2^u*2^n ∣ E)
    (he : E ∣ k) (hshort : (2^n+18)*E ≤ 6*u*2^u) :
    (k^4-1).gcd (2^E-1) = k-1 := by
  have hcop : ((k+1)*(k^2+1)).Coprime (2^E-1) := by
    by_contra hh
    obtain ⟨q,hq,hqs,hqE⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have horder := (order_test _ _).mpr hqE
    have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos he (by omega : 0 < k)) horder
    have h := lower hk hu hn hq hc (hd.trans he) hqs (horder.trans he)
    exact (not_lt_of_ge hshort) (h.trans_le (Nat.mul_le_mul_left _ hle))
  have hf : k^4-1 = ((k+1)*(k^2+1))*(k-1) := by
    apply Nat.sub_eq_of_eq_add
    have h := Nat.sub_add_cancel hk.le
    generalize k-1=z at *; rw [←h]; ring
  obtain ⟨e,he'⟩ := hd
  have hpred : k-1 ∣ 2^E-1 := by
    rw [he',pow_mul]
    exact (hc ▸ dvd_mul_right _ _).trans (Nat.sub_one_dvd_pow_sub_one _ _)
  rw [hf,hcop.gcd_mul_left_cancel, Nat.gcd_eq_left hpred]

end HaslerSuccessorGrowth
#print axioms HaslerSuccessorGrowth.lower
#print axioms HaslerSuccessorGrowth.short_gcd

#print axioms HaslerSuccessorGrowth.single
