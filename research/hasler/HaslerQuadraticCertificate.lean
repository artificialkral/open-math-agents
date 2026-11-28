import HaslerFermatOrderLayer

namespace HaslerQuadraticCertificate
open private order_test from HaslerOrderInterface

/-- A shared odd prime between the order at a quadratic-successor divisor
and x-1 obstructs the quadratic order test. The factor x is the base of
the omitted complement, and q need not be prime. -/
theorem obstruction {k x H p q : ℕ} (hk : 1 < k) (hx : 1 ≤ x)
    (hC : x^H-1=(k-1)*(x+1)) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpx : (x:ZMod p)=1) (hord : p ∣ orderOf (2 : ZMod q)) (hq : q ∣ k^2+1) :
    ¬ orderOf (2 : ZMod (k^2+1)) ∣ k := by
  intro hs
  have hkper := (order_test q k).mpr (hq.trans ((order_test _ _).mp hs))
  have hpk := hord.trans hkper
  have he : k*(x+1)=x^H+x := by
    have := Nat.sub_add_cancel hk.le
    have := Nat.sub_add_cancel (Nat.one_le_pow H x hx)
    nlinarith
  have hz := congrArg (fun a : ℕ => (a : ZMod p)) he
  push_cast at hz
  rw [hpx,(ZMod.natCast_eq_zero_iff _ _).mpr hpk] at hz
  have htwo : (2 : ZMod p) = 0 := by simpa [one_add_one_eq_two] using hz.symm
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp htwo))

/-- Two independently variable index classes force 73 into the quadratic
successor with order nine, while the candidate is prime to three. The
smallest admissible width is H=4, i.e. t-u=2. -/
theorem seventy_three {k u h : ℕ} (hk : 1 < k) (hu : u ≡ 3 [MOD 6])
    (hh : h ≡ 2 [MOD 6]) (hC : 2^(2^u*2^h)-1=(k-1)*(2^(2^u)+1)) :
    73 ∣ k^2+1 ∧ ¬ orderOf (2 : ZMod (k^2+1)) ∣ k := by
  let v := (2:ℕ)^u
  let X := (2:ℕ)^v
  let H := (2:ℕ)^h
  have h2 : 0 < X := by dsimp [X]; positivity
  have hv : v ≡ 8 [MOD 9] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    dsimp [v]
    push_cast
    rw [pow_eq_pow_of_modEq hu (by decide : (2 : ZMod 9)^6=1)]
    decide
  have hH : H ≡ 4 [MOD 9] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    dsimp [H]
    push_cast
    rw [pow_eq_pow_of_modEq hh (by decide : (2 : ZMod 9)^6=1)]
    decide
  have hX : (X:ZMod 73)=37 := by
    dsimp [X]
    push_cast
    rw [pow_eq_pow_of_modEq hv (by decide : (2:ZMod 73)^9=1)]
    decide
  have hA : (X : ZMod 73)^H=32 := by
    dsimp [X]
    push_cast
    rw [←pow_mul,pow_eq_pow_of_modEq (hv.mul hH) (by decide : (2:ZMod 73)^9=1)]
    decide
  have hf : X^H-1=(k-1)*(X+1) := by
    rw [pow_mul] at hC
    exact hC
  have he : k*(X+1)=X^H+X := by
    have := Nat.sub_add_cancel hk.le
    have := Nat.sub_add_cancel (Nat.one_le_pow H X h2)
    nlinarith
  have hq : 73 ∣ k^2+1 := by
    have hz := congrArg (fun a : ℕ => (a:ZMod 73)) he
    push_cast at hz
    rw [hA,hX] at hz
    have hkq : (k : ZMod 73)=46 := by
      calc
        _ = k * ((37+1)*25 : ZMod 73) := by rw [show ((37+1)*25 : ZMod 73)=1 by decide,mul_one]
        _ = (32+37)*25 := by rw [←mul_assoc,hz]
        _ = _ := by decide
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hkq]
    decide
  refine ⟨hq,obstruction hk h2 hf Nat.prime_three (by decide) ?_ ?_ hq⟩
  · have hu1 : u ≠ 0 := by change u%6=3%6 at hu; omega
    have hv2 := dvd_pow_self 2 hu1
    obtain ⟨c,hc⟩ := hv2
    dsimp [X,v]
    push_cast
    rw [hc,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
  · have he : orderOf (2 : ZMod 73)=9 := by
      apply (orderOf_eq_iff (by decide : 0 < 9)).mpr
      refine ⟨by decide,?_⟩
      intro j hj hj0
      interval_cases j <;> decide
    rw [he]
    decide

#print axioms obstruction
#print axioms seventy_three
end HaslerQuadraticCertificate