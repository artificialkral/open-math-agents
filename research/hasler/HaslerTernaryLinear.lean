import HaslerFermatOrderLayer

namespace HaslerTernaryLinear

open private order_test from HaslerOrderInterface

/-- A base-three test for a base-two candidate. A common prime of the
two explicit odd numbers forces a local period on the linear successor
whose odd part cannot divide k. -/
theorem necessary {k u n : ℕ} (hk : 1<k) (hn : 0<n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hlin : orderOf (2 : ZMod (k+1)) ∣ k) :
    (3*2^(2^u)+1).Coprime (3^(2^n-1)+1) := by
  let v := (2:ℕ)^u
  let x := (2:ℕ)^v
  let h := (2:ℕ)^n
  have hc := (HaslerFermatOrderLayer.spectrum hk hn hC hD).1
  have hsum : (k+1)*(x+1)=x^h+2*x+1 := by
    rw [pow_mul] at hC
    change x^h-1=(k-1)*(x+1) at hC
    have h1 := Nat.sub_add_cancel hk.le
    have h2 := Nat.sub_add_cancel (Nat.one_le_pow h x (Nat.one_le_pow v 2 (by decide)))
    nlinarith
  by_contra hh
  obtain ⟨q,hq,hqR,hqS⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hq2 : q≠2 := by
    rintro rfl
    have hx2 := dvd_pow_self 2 (pow_ne_zero u (by decide : (2:ℕ)≠0))
    have hh := dvd_mul_of_dvd_right hx2 3
    omega
  let : Fact q.Prime := ⟨hq⟩
  let X := (x : ZMod q)
  have hxneg : 3*X = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hqR
    push_cast at z
    apply eq_neg_of_add_eq_zero_left
    simpa [X,x,v] using z
  have h3 : (3 : ZMod q)^(h-1) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hqS
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have hodd : Odd (h-1) := by
    have hh : 2 ∣ h := dvd_pow_self 2 hn.ne'
    have hp : 0<h := by dsimp [h]; positivity
    exact ⟨h/2-1,by omega⟩
  have hX1 : X^(h-1)=1 := by
    have hz := congrArg (fun a : ZMod q => a^(h-1)) hxneg
    rw [mul_pow,h3,hodd.neg_one_pow] at hz
    linear_combination -hz
  have hXpow : X^h=X := by
    have hh : h-1+1=h := Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))
    calc
      X^h = X^(h-1+1) := by rw [hh]
      _ = X := by rw [pow_succ,hX1,one_mul]
  have ht2 : (2 : ZMod q) ≠ 0 := by
    intro hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hplus : X+1≠0 := by
    intro hh
    exact ht2 (by linear_combination 3*hh-hxneg)
  have hqk : q ∣ k+1 := by
    have hz := congrArg (fun z : ℕ => (z : ZMod q)) hsum
    push_cast at hz
    change ((k : ZMod q)+1)*(X+1)=X^h+2*X+1 at hz
    rw [hXpow] at hz
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    apply mul_right_cancel₀ hplus
    linear_combination hz+hxneg
  let d := orderOf (2 : ZMod q)
  have hdk : d ∣ k := (order_test q k).mpr (hqk.trans ((order_test _ _).mp hlin))
  have hdp : d ∣ v*(h-1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul]
    simpa [X,x] using hX1
  have hdv := (hc.coprime_dvd_left hdk).dvd_mul_right.mp hdp
  have hXeq : X=1 := by simpa [X,x] using orderOf_dvd_iff_pow_eq_one.mp hdv
  have hq4 : q ∣ 4 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast; rw [hXeq] at hxneg; linear_combination hxneg)
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow (show q∣2^2 from hq4)))

/-- Odd predecessor exponent t=u+n in an infinite family. Both
indices can vary independently in the indicated classes. -/
theorem nineteen {k u n : ℕ} (hk : 1<k) (hn : 0<n)
    (hu6 : u ≡ 5 [MOD 6]) (hn6 : 6 ∣ n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k) :
    ¬ orderOf (2 : ZMod (k+1)) ∣ k := by
  intro hs
  have hc := necessary hk hn hC hD hs
  have hu5 : 5 ≤ u := by change u%6=5%6 at hu6; omega
  obtain ⟨j,hj⟩ : 6 ∣ u-5 := (Nat.modEq_iff_dvd' hu5).mp hu6.symm
  have hv : (2:ℕ)^u ≡ 14 [MOD 18] := by
    rw [show u=5+6*j by omega,pow_add,pow_mul]
    have hh : (2:ℕ)^5 * (2^6)^j ≡ 2^5 [MOD 18] := by
      clear hj
      induction j with
      | zero => decide
      | succ j ih =>
          rw [pow_succ (2^6 : ℕ) j,←mul_assoc]
          exact (ih.mul_right _).trans (by decide)
    exact hh.trans (by decide)
  have hx : 19 ∣ 3*2^(2^u)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [pow_eq_pow_of_modEq hv (by decide : (2 : ZMod 19)^18 = 1)]
    decide
  have hh : (2:ℕ)^n ≡ 1 [MOD 9] := by
    obtain ⟨a,rfl⟩ := hn6
    rw [pow_mul]
    simpa only [one_pow] using (by decide : (2:ℕ)^6 ≡ 1 [MOD 9]).pow a
  have h2 : 2 ∣ (2:ℕ)^n := dvd_pow_self 2 hn.ne'
  have hp := Nat.one_le_pow n 2 (by decide)
  have hh18 : (2:ℕ)^n-1 ≡ 9 [MOD 18] := by
    change 2^n%9=1%9 at hh
    change (2^n-1)%18=9%18
    omega
  have hy : 19 ∣ 3^(2^n-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [pow_eq_pow_of_modEq hh18 (by decide : (3 : ZMod 19)^18=1)]
    decide
  exact (by decide : ¬19 ∣ 1) (hc.gcd_eq_one ▸ Nat.dvd_gcd hx hy)

/-- For arbitrary even x and positive even h the endpoint and base-three
tests capture the exact same divisor of the linear successor. -/
theorem endpoint_gcd {k x h : ℕ} (hk : 1<k) (hxp : 0<x) (hx : Even x)
    (hhp : 0<h) (hh : Even h) (hC : x^h-1=(k-1)*(x+1)) :
    (k+1).gcd (3*x+1) = (3*x^h+1).gcd (3*x+1) ∧
    (3*x^h+1).gcd (3*x+1) = (3^(h-1)+1).gcd (3*x+1) := by
  let R := 3*x+1
  let X := (x : ZMod R)
  have hR : 3*X = -1 := by
    have hz := ZMod.natCast_self R
    conv_lhs at hz => arg 1; change 3*x+1
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h2R : (2:ℕ).Coprime R := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    obtain ⟨c,hc⟩ := hx; dsimp [R]; omega
  have hcoeff : (3*(x+1)).Coprime R := by
    have hz : 3*(x+1) ≡ 2 [MOD R] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast; change 3*(X+1)=2; linear_combination hR
    exact hz.gcd_eq.trans h2R.gcd_eq_one
  have h3R : (3:ℕ).Coprime R := hcoeff.coprime_dvd_left (dvd_mul_right _ _)
  have hsum : 3*(x+1)*(k+1) = 3*x^h+1+2*R := by
    have h1 := Nat.sub_add_cancel hk.le
    have h2 := Nat.sub_add_cancel (Nat.one_le_pow h x hxp)
    dsimp [R]; nlinarith
  have hfirst : 3*(x+1)*(k+1) ≡ 3*x^h+1 [MOD R] := by
    rw [hsum]
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left R 2)).add_left (3*x^h+1)
  have hsecond : 3^(h-1)*(3*x^h+1) ≡ 3^(h-1)+1 [MOD R] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    change (3:ZMod R)^(h-1)*(3*X^h+1)=3^(h-1)+1
    have he : (3:ZMod R)^(h-1)*3=3^h := by rw [←pow_succ,Nat.sub_add_cancel hhp]
    calc
      (3:ZMod R)^(h-1)*(3*X^h+1) = (3*X)^h+3^(h-1) := by rw [mul_pow,←he]; ring
      _ = 3^(h-1)+1 := by rw [hR,hh.neg_one_pow]; ring
  have h1 := hfirst.gcd_eq
  have h2 := hsecond.gcd_eq
  rw [hcoeff.gcd_mul_left_cancel] at h1
  rw [(h3R.pow_left _).gcd_mul_left_cancel] at h2
  exact ⟨h1,h2⟩

/-- An accepted linear successor test separates the prime factors of the
two shifted Fermat numbers at indices u and u+n. -/
theorem separate_endpoints {k u n : ℕ} (hk : 1<k) (hn : 0<n)
    (hC : 2^(2^u*2^n)-1 = (k-1)*(2^(2^u)+1)) (hD : 2^u*2^n ∣ k)
    (hlin : orderOf (2 : ZMod (k+1)) ∣ k) :
    (k+1).Coprime (3*2^(2^u)+1) ∧ (3*2^(2^(u+n))+1).Coprime (3*2^(2^u)+1) := by
  have hc := (necessary hk hn hC hD hlin).symm.gcd_eq_one
  rw [pow_mul] at hC
  obtain ⟨h1,h2⟩ := endpoint_gcd hk (pow_pos (by decide) _) (even_iff_two_dvd.mpr
    (dvd_pow_self 2 (pow_ne_zero u (by decide : (2:ℕ)≠0)))) (pow_pos (by decide) _)
    (even_iff_two_dvd.mpr (dvd_pow_self 2 hn.ne')) hC
  rw [pow_add 2 u n,pow_mul]
  exact ⟨h1.trans (h2.trans hc),h2.trans hc⟩

end HaslerTernaryLinear
#print axioms HaslerTernaryLinear.necessary
#print axioms HaslerTernaryLinear.nineteen
#print axioms HaslerTernaryLinear.endpoint_gcd
#print axioms HaslerTernaryLinear.separate_endpoints