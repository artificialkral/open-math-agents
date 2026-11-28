import HaslerFermatBoundary

namespace HaslerAurifeuillean

open private order_test from HaslerOrderInterface

/-- A quadratic-successor obstruction obtained by factoring 2^(2L)+1.
The proof takes a prime of the explicit factor 2 y (y−1)+1, y=2^b.
It uses no assumption that either Aurifeuillean factor is prime. -/
theorem obstruction_at_period {k v D b L : ℕ} (hk : 1 < k) (hb : 0 < b) (h4 : 4 ∣ b)
    (hL : L = 2*b+1) (ht : v ≡ b [MOD 4*L])
    (hD : D+2*b ≡ 0 [MOD 4*L]) (hc : k.Coprime L)
    (hC : 2^D-1 = (k-1)*(2^v+1)) :
    ¬orderOf (2 : ZMod (k^2+1)) ∣ k := by
  let y : ℕ := 2^b
  let F := 2*y*(y-1)+1
  have hy : 1 < y := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hb.ne'
  have hF : 1 < F := by
    have hpos : 0 < 2*y*(y-1) := Nat.mul_pos (by omega) (by omega)
    dsimp [F]; omega
  have hy15 : y ≡ 1 [MOD 15] := by
    obtain ⟨a,ha⟩ := h4
    dsimp [y]; rw [ha,pow_mul]
    simpa only [one_pow] using (by decide : (2:ℕ)^4 ≡ 1 [MOD 15]).pow a
  have hF15 : F ≡ 1 [MOD 15] := by
    have h := hy15.sub hy.le (by decide : 1 ≤ 1) (Nat.ModEq.rfl : 1 ≡ 1 [MOD 15])
    exact (((hy15.mul_left 2).mul h).add_right 1)
  have hcop15 : F.Coprime 15 := hF15.gcd_eq.trans (by decide)
  obtain ⟨q,hq,hqF⟩ := Nat.exists_prime_and_dvd hF.ne'
  have hnot15 : ¬q ∣ 15 := fun h => hq.not_dvd_one (hcop15.gcd_eq_one ▸ Nat.dvd_gcd hqF h)
  let : Fact q.Prime := ⟨hq⟩
  let Y := (y : ZMod q)
  have hQ : 2*Y^2-2*Y+1 = 0 := by
    have zz := (ZMod.natCast_eq_zero_iff F q).mpr hqF
    dsimp [F] at zz
    push_cast [Nat.cast_sub hy.le] at zz
    dsimp [Y]; linear_combination zz
  have hY : (2 : ZMod q)^b = Y := by dsimp [Y,y]; push_cast; rfl
  have hPL : (2 : ZMod q)^L = 2*Y^2 := by
    rw [hL,pow_succ,mul_comm 2 b,pow_mul,hY]; ring
  have hneg : (2 : ZMod q)^(2*L) = -1 := by
    rw [mul_comm 2 L,pow_mul,hPL]
    linear_combination (2*Y^2+2*Y+1)*hQ
  have hper : (2 : ZMod q)^(4*L) = 1 := by
    rw [show 4*L = (2*L)*2 by omega,pow_mul,hneg]; ring
  let x := (2:ℕ)^v
  let E := (2 : ZMod q)^D
  have hcast : (x : ZMod q) = Y := by
    dsimp [x]; push_cast; exact (pow_eq_pow_of_modEq ht hper).trans hY
  have hEY : E*Y^2 = 1 := by
    have z := pow_eq_pow_of_modEq hD hper
    rw [pow_zero,pow_add,mul_comm 2 b,pow_mul,hY] at z
    exact z
  have hK : k*(x+1) = 2^D+x := by
    have h1 := Nat.sub_add_cancel hk.le
    calc
      k*(x+1) = (k-1)*(x+1)+(x+1) := by
        conv_lhs => arg 1; rw [← h1]
        ring
      _ = 2^D+x := by
        change (k-1)*(2^v+1)+(2^v+1) = _
        rw [← hC]
        have := Nat.one_le_pow D 2 (by decide)
        change 2^D-1+(x+1) = 2^D+x
        omega
  have hKq : (k : ZMod q)*(Y+1) = E+Y := by
    have hz := congrArg (fun a : ℕ => (a : ZMod q)) hK
    push_cast at hz; rw [hcast] at hz; exact hz
  have hY1 : Y+1 ≠ 0 := by
    intro hz
    have hfive : (5 : ZMod q) = 0 := by linear_combination hQ-(2*Y-4)*hz
    exact hnot15 (((ZMod.natCast_eq_zero_iff 5 q).mp hfive).trans (by decide))
  have hrel : (k : ZMod q)*Y^2 = Y^2-Y+1 := by
    apply mul_right_cancel₀ hY1
    linear_combination Y^2*hKq+hEY
  have hZ : ((k : ZMod q)^2+1)*Y^4 = 0 := by
    linear_combination ((k : ZMod q)*Y^2+(Y^2-Y+1))*hrel + (Y^2+1)*hQ
  have hY0 : Y ≠ 0 := by intro hy0; rw [hy0,zero_pow (by decide : 2 ≠ 0),mul_zero] at hEY; exact zero_ne_one hEY
  have hdiv : q ∣ k^2+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast; exact (mul_eq_zero.mp hZ).resolve_right (pow_ne_zero _ hY0))
  intro hs
  have hqk := (order_test q k).mpr (hdiv.trans ((order_test _ _).mp hs))
  have hq4 := (hc.coprime_dvd_left hqk).dvd_mul_right.mp (orderOf_dvd_of_pow_eq_one hper)
  exact hnot15 ((order_test q 4).mp hq4)

/-- The minimal-complement specialization of the general period obstruction. -/
theorem obstruction {k t b L : ℕ} (hk : 1 < k) (hb : 0 < b) (h4 : 4 ∣ b)
    (hL : L = 2*b+1) (ht : t ≡ b [MOD 4*L])
    (hD : 2^t+2*b ≡ 0 [MOD 4*L]) (hc : k.Coprime L)
    (hC : 2^(2^t)-1 = (k-1)*(2^t+1)) :
    ¬ orderOf (2 : ZMod (k^2+1)) ∣ k :=
  obstruction_at_period hk hb h4 hL ht hD hc hC

end HaslerAurifeuillean
#print axioms HaslerAurifeuillean.obstruction_at_period
#print axioms HaslerAurifeuillean.obstruction
