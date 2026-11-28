import HaslerFermatLinearGap

namespace HaslerFermatQuadraticLayers

open private derivative from HaslerFermatLinearGap
open private local_layer from HaslerFermatOrderLayer
open private order_test from HaslerOrderInterface

/-- The order at a prime detecting (2^a ± 1)^2 = -1 cannot
contain 8. Squaring the two conjugate factors gives 2^(8a)=16. -/
private theorem shifted_square {q a : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (ha : 0<a) (z : ZMod q) (hz : z=(2 : ZMod q)^a)
    (he : (z+1)^2=-1 ∨ (z-1)^2=-1) : ¬ 8 ∣ orderOf (2 : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have h4 : z^4 = -4 := by
    rcases he with h|h
    · linear_combination (z^2-2*z+2)*h
    · linear_combination (z^2+2*z+2)*h
  have h8 : (2 : ZMod q)^(8*a)=2^4 := by
    rw [mul_comm 8 a,pow_mul,←hz,show (8:ℕ)=4*2 by decide,pow_mul,h4]; ring
  have hper : orderOf (2 : ZMod q) ∣ 8*a-4 := by
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (pow_ne_zero 4 htwo)
    rw [←pow_add,Nat.sub_add_cancel (by omega : 4≤8*a),one_mul,h8]
  intro h
  have := h.trans hper
  omega

/-- Even without either order test, the quadratic successor avoids all
prime divisors of the Mersenne number at four times the candidate's
predecessor period. No upper bound on the indices is needed. -/
theorem quadratic_coprime {k u n : ℕ} (hk : 1<k) (hu : 2≤u) (hn : 2≤n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) :
    (k^2+1).Coprime (2^(4*(2^u*2^n))-1) := by
  let v := (2:ℕ)^u
  let D := v*2^n
  let x := (2:ℕ)^v
  have hv : 0<v := by dsimp [v]; positivity
  have hx : 1<x := one_lt_pow₀ (by decide : 1<(2:ℕ)) hv.ne'
  have hDP : D=2^(u+n) := (pow_add 2 u n).symm
  have hsum : k*(x+1)=2^D+x := by
    change 2^D-1=(k-1)*(x+1) at hC
    have h1 := Nat.sub_add_cancel hk.le
    have h2 := Nat.sub_add_cancel (Nat.one_le_pow D 2 (by decide))
    nlinarith
  by_contra hh
  obtain ⟨q,hq,hqk,hqM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hd : orderOf (2 : ZMod q) ∣ 4*D := (order_test _ _).mpr hqM
  have hDpos : 0<D := by dsimp [D]; positivity
  have hq2 : q≠2 := by
    rintro rfl
    have he := dvd_pow_self 2 (by omega : 4*D≠0)
    change 2 ∣ 2^(4*D)-1 at hqM
    have hp := Nat.one_le_pow (4*D) 2 (by decide)
    omega
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have hneg : (-1 : ZMod q) ≠ 1 := fun h => htwo (by linear_combination -h)
  let X := (x : ZMod q)
  let A := (2 : ZMod q)^D
  have hX : (2 : ZMod q)^v = X := by dsimp [X,x]; push_cast; rfl
  have hX0 : X≠0 := hX ▸ pow_ne_zero v htwo
  have hkq : (k : ZMod q)^2+1=0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hqk
    push_cast at hz; exact hz
  have hAX : (A+X)^2+(X+1)^2=0 := by
    have hz := congrArg (fun a : ℕ => (a : ZMod q)) hsum
    push_cast at hz
    change (k : ZMod q)*(X+1)=A+X at hz
    rw [←hz]
    linear_combination (X+1)^2*hkq
  have hA : (A^2)^2=1 := by
    have h := orderOf_dvd_iff_pow_eq_one.mp hd
    rwa [mul_comm 4 D,pow_mul,show (4:ℕ)=2*2 by decide,pow_mul] at h
  rcases sq_eq_one_iff.mp hA with h|h
  · rcases sq_eq_one_iff.mp h with hpos|hminus
    · have hx2 : (X+1)^2=0 := by
        apply mul_left_cancel₀ htwo
        rw [hpos] at hAX
        linear_combination hAX
      have hm : X = -1 := eq_neg_of_add_eq_zero_left (by by_contra hnz; exact (pow_ne_zero 2 hnz) hx2)
      have hqx : q ∣ 2^(2^u*1)+1 := by
        rw [mul_one]; apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast; change (2 : ZMod q)^v+1=0
        rw [hX,hm]; ring
      obtain ⟨w,hw,ho⟩ := local_layer hq hq2 hqx
      have h8 : 8 ∣ orderOf (2 : ZMod q) := (pow_dvd_pow 2 (by omega : 3≤u+1)).trans (ho ▸ dvd_mul_right _ _)
      let b := (2:ℕ)^(n-1)
      have hb : 2^n=2*b := by dsimp [b]; rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤n)]
      have hf : x^(2*b)-1=(k-1)*(x+1) := by
        rw [←hb]; dsimp [x,v]; rwa [←pow_mul]
      have hh := derivative hk hx hf hm
      have hb' := congrArg (fun z : ℕ => (z : ZMod q)) hb
      push_cast at hb'
      have hk' : (k : ZMod q)=1-2^n := by rw [hb']; exact hh
      rw [hk'] at hkq
      exact shifted_square hq hq2 (by omega : 0<n) _ rfl (Or.inr (by linear_combination hkq)) h8
    · have hsq : X^2 = -1 := by
        apply mul_left_cancel₀ htwo
        rw [hminus] at hAX
        linear_combination hAX
      have h4 : X^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hsq]; ring
      have hh : 4 ∣ (2:ℕ)^n := pow_dvd_pow 2 hn
      have hAX' : A = X^(2^n) := by dsimp [A,D]; rw [pow_mul,hX]
      obtain ⟨b,hb⟩ := hh
      rw [hb,pow_mul,h4,one_pow] at hAX'
      exact hneg (hminus.symm.trans hAX')
  · have hx1 : A+X+1=0 := by
      apply mul_left_cancel₀ (mul_ne_zero htwo hX0)
      linear_combination hAX-h
    have hsq : (X+1)^2 = -1 := by
      linear_combination h+(X+1-A)*hx1
    have hnot := shifted_square hq hq2 hv X hX.symm (Or.inl hsq)
    rw [hDP,show 4*2^(u+n)=2^((u+n)+2) by rw [pow_add 2 (u+n) 2]; ring] at hd
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hjle : j≤2 := by
      by_contra! hj'
      exact hnot (he ▸ pow_dvd_pow 2 (by omega : 3≤j))
    have hDj : 2^j ∣ D := hDP ▸ pow_dvd_pow 2 (by omega)
    have hAz : A=1 := orderOf_dvd_iff_pow_eq_one.mp (he ▸ hDj)
    rw [hAz,one_pow] at h
    exact hneg h.symm

/-- The gcd with the full fourth-power target is exactly its predecessor. -/
theorem fourth_gcd {k u n : ℕ} (hk : 1<k) (hu : 2≤u) (hn : 2≤n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k) :
    (k^4-1).gcd (2^(4*(2^u*2^n))-1) = k-1 := by
  have h1 := HaslerFermatLinearGap.coprime_four_periods hk hn hC hD
  have h2 := quadratic_coprime hk hu hn hC
  have hf : k^4-1 = ((k+1)*(k^2+1))*(k-1) := by
    apply Nat.sub_eq_of_eq_add
    have h := Nat.sub_add_cancel hk.le
    generalize k-1=z at *; rw [←h]; ring
  have hd : k-1 ∣ 2^(4*(2^u*2^n))-1 := by
    rw [mul_comm 4 _,pow_mul]
    exact (hC ▸ dvd_mul_right _ _).trans (Nat.sub_one_dvd_pow_sub_one _ _)
  rw [hf,(h1.mul_left h2).gcd_mul_left_cancel _,Nat.gcd_eq_left hd]

end HaslerFermatQuadraticLayers
#print axioms HaslerFermatQuadraticLayers.quadratic_coprime
#print axioms HaslerFermatQuadraticLayers.fourth_gcd