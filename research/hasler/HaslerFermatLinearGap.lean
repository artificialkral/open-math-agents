import HaslerFermatOrderLayer
import HaslerMergedLadder

namespace HaslerFermatLinearGap

open private order_test from HaslerOrderInterface
open private local_layer from HaslerFermatOrderLayer
open private modEq_one_of_prime_divisors from HaslerQuadraticGap

/-- A divided difference at x = -1 computes k modulo each prime of the
omitted layer even though its denominator vanishes there. -/
private theorem derivative {k x b q : ℕ} (hk : 1<k) (hx : 1<x)
    (hC : x^(2*b)-1 = (k-1)*(x+1)) (hneg : (x : ZMod q) = -1) :
    (k : ZMod q) = 1-2*b := by
  let G := ∑ i ∈ Finset.range b, (x^2)^i
  have hfac : (x+1)*(x-1) = x^2-1 := by
    apply Nat.eq_sub_of_add_eq
    have he := Nat.sub_add_cancel hx.le; generalize x-1 = z at *; rw [← he]; ring
  have hprod : (k-1)*(x+1) = (G*(x-1))*(x+1) := by
    rw [← hC,pow_mul]
    calc
      (x^2)^b-1 = G*(x^2-1) := (geom_sum_mul_of_one_le (Nat.one_le_pow _ _ hx.le) _).symm
      _ = (G*(x-1))*(x+1) := by rw [← hfac]; ring
  have hp := Nat.eq_of_mul_eq_mul_right (by omega : 0 < x+1) hprod
  have hz := congrArg (fun a : ℕ => (a : ZMod q)) hp
  have hg : (G : ZMod q) = b := by simp [G,hneg]
  push_cast [Nat.cast_sub hk.le,Nat.cast_sub hx.le] at hz
  rw [hg,hneg] at hz
  linear_combination hz

/-- The linear successor avoids all prime divisors of three consecutive
dyadic layers, including both layers beyond the full predecessor Mersenne
number. The hypothesis D ∣ k supplies the bound on the omitted index. -/
theorem coprime_four_periods {k u n : ℕ} (hk : 1 < k) (hn : 2 ≤ n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k) :
    (k+1).Coprime (2^(4*(2^u*2^n))-1) := by
  let v := (2:ℕ)^u
  let D := v*2^n
  let x := (2:ℕ)^v
  have hv : 0 < v := by dsimp [v]; positivity
  have hx : 1 < x := one_lt_pow₀ (by decide : 1<(2:ℕ)) hv.ne'
  have hbig : 0 < D := by dsimp [D]; positivity
  have hsum : k*(x+1)=2^D+x := by
    change 2^D-1=(k-1)*(x+1) at hC
    have h1 := Nat.sub_add_cancel hk.le
    have h2 := Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
    nlinarith
  have hDP : D = 2^(u+n) := (pow_add 2 u n).symm
  have htwoD : 2 ∣ D := hDP ▸ dvd_pow_self 2 (by omega)
  have hnv : u+n ≤ v := by
    have hz := hD.trans (dvd_mul_right k (x+1))
    change D ∣ k*(x+1) at hz
    rw [hsum] at hz
    have hdiv : D ∣ 2^D := by
      conv_lhs => rw [hDP]
      exact pow_dvd_pow _ (hDP ▸ (Nat.lt_two_pow_self (n := u+n)).le)
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp
      (hDP ▸ ((Nat.dvd_add_iff_right hdiv).mpr hz) : 2^(u+n) ∣ 2^v)
  by_contra hh
  obtain ⟨q,hq,hqk,hqM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hh := htwoD.trans hD
    omega
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hneg : (-1 : ZMod q) ≠ 1 := fun hh => htwo (by linear_combination -hh)
  let X := (x : ZMod q)
  let A := (2 : ZMod q)^D
  have hX : (2 : ZMod q)^v = X := by dsimp [X,x]; push_cast; rfl
  have hX0 : X ≠ 0 := hX ▸ pow_ne_zero v htwo
  have hkq : (k : ZMod q) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hqk
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hAX : A+2*X+1 = 0 := by
    have h := congrArg (fun a : ℕ => (a : ZMod q)) hsum
    push_cast at h
    rw [hkq] at h
    dsimp [A,X]; linear_combination -h
  have hper : orderOf (2 : ZMod q) ∣ 4*D := (order_test q _).mpr hqM
  have hA : (A^2)^2=1 := by
    have h := orderOf_dvd_iff_pow_eq_one.mp hper
    rwa [mul_comm 4 D,pow_mul,show (4:ℕ)=2*2 by decide,pow_mul] at h
  rcases sq_eq_one_iff.mp hA with h|h
  · rcases sq_eq_one_iff.mp h with hpos|hminus
    · have hm : X = -1 := by
        apply mul_left_cancel₀ htwo
        linear_combination hAX-hpos
      let b := (2:ℕ)^(n-1)
      have hb : 2^n=2*b := by dsimp [b]; rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤n)]
      have hf : x^(2*b)-1=(k-1)*(x+1) := by
        rw [← hb]; dsimp [x,v]; rwa [←pow_mul]
      have hh := derivative hk hx hf hm
      rw [hkq] at hh
      have hbq : (b : ZMod q) = 1 := by
        apply mul_left_cancel₀ htwo
        linear_combination hh
      have ho : orderOf (2 : ZMod q) ∣ n-1 := by
        apply orderOf_dvd_of_pow_eq_one
        simpa [b] using hbq
      have hqx : q ∣ 2^(2^u*1)+1 := by
        rw [mul_one]; apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast; change (2 : ZMod q)^v+1=0
        rw [hX,hm]; ring
      obtain ⟨w,hw,he⟩ := local_layer hq hq2 hqx
      rw [Nat.dvd_one.mp hw,mul_one,pow_succ] at he
      have hle := Nat.le_of_dvd (by omega : 0<n-1) (he ▸ ho : v*2 ∣ n-1)
      omega
    · exact hX0 (mul_left_cancel₀ htwo (by linear_combination hAX-hminus))
  · have hQ : 2*X^2+2*X+1=0 := by
      apply mul_left_cancel₀ htwo
      linear_combination h+(2*X+1-A)*hAX
    let L := 2*v+1
    have hper2 : orderOf (2 : ZMod q) ∣ 4*L := by
      apply orderOf_dvd_of_pow_eq_one
      have hL : (2 : ZMod q)^L = 2*X^2 := by
        dsimp [L]; rw [pow_succ,mul_comm 2 v,pow_mul,hX]; ring
      have hz : (2 : ZMod q)^(2*L) = -1 := by
        rw [mul_comm 2 L,pow_mul,hL]
        linear_combination (2*X^2-2*X+1)*hQ
      rw [show 4*L=(2*L)*2 by omega,pow_mul,hz]; ring
    have hc : D.Coprime L := by
      rw [hDP]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [L]; omega)).pow_left _
    have h4 := Nat.dvd_gcd hper hper2
    rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at h4
    have h2D : 4 ∣ D*2 := by
      obtain ⟨c,hc'⟩ := htwoD
      exact ⟨c,by rw [hc']; ring⟩
    have hz := orderOf_dvd_iff_pow_eq_one.mp (h4.trans h2D)
    rw [pow_mul] at hz
    exact hneg (h.symm.trans hz)

/-- If the linear successor has a dyadic order then the true valuation of
k is at least four steps beyond the predecessor's period exponent. -/
theorem dyadic_linear_gap {k u n j : ℕ} (hk : 1 < k) (hn : 2 ≤ n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hlin : orderOf (2 : ZMod (k+1))=2^j) : 2^(u+n+4) ∣ k := by
  have hc := coprime_four_periods hk hn hC hD
  have hm : k+1 ≡ 1 [MOD 2^(u+n+4)] := by
    apply modEq_one_of_prime_divisors (by omega)
    intro q hq hqk
    have hz := (order_test (k+1) (2^j)).mp (hlin ▸ dvd_refl _)
    have hl := (order_test q (2^j)).mpr (hqk.trans hz)
    obtain ⟨s,hs,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hl
    have hmin : u+n+3 ≤ s := by
      by_contra! hbad
      have hsmall : orderOf (2 : ZMod q) ∣ 4*(2^u*2^n) := by
        rw [he,←pow_add,show 4*2^(u+n)=2^((u+n)+2) by rw [pow_add 2 (u+n) 2]; ring]
        exact pow_dvd_pow 2 (by omega)
      exact hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hqk ((order_test _ _).mp hsmall))
    exact (Nat.modEq_of_dvd' hq.one_le ((pow_dvd_pow 2 (by omega : u+n+4≤s+1)).trans
      (HaslerPartial.h2_prime_extra_two hq (by omega) he))).symm
  exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ k+1)).mp hm.symm

end HaslerFermatLinearGap
#print axioms HaslerFermatLinearGap.coprime_four_periods
#print axioms HaslerFermatLinearGap.dyadic_linear_gap