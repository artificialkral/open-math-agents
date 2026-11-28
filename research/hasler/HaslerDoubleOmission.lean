import HaslerFermatBoundary

namespace HaslerDoubleOmission

open private order_test from HaslerOrderInterface
open private fermat_order from HaslerFermatBoundary

/-- Omitting layers zero and four while keeping 1, 2, 3 and 5 yields
genuine dyadic predecessor candidates with a nontrivial own-Mersenne gcd. -/
theorem family (j : ℕ) :
    let u := 18+20*j
    let v := (2:ℕ)^u
    let x := (2:ℕ)^v
    let N := 1+(x-1)*(x^2+1)*(x^4+1)*(x^8+1)*(x^32+1)
    x ≡ 192 [MOD 253] ∧ 253 ∣ N ∧ 23 ∣ N.gcd (2^N-1) ∧
      orderOf (2 : ZMod (N-1)) = 64*v ∧ 64*v ∣ N := by
  intro u v x N
  let R := (x^2+1)*(x^4+1)*(x^8+1)*(x^32+1)
  have hu : 18≤u := by dsimp [u]; omega
  have hv : 0<v := by dsimp [v]; positivity
  have hx : 1<x := one_lt_pow₀ (by decide : 1<(2:ℕ)) hv.ne'
  have hper : v ≡ 14 [MOD 110] := by
    change (2:ℕ)^(18+20*j) ≡ 14 [MOD 110]
    clear hu hv hx
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 18+20*(j+1)=18+20*j+20 by omega,pow_add]
      exact (ih.mul_right _).trans (by decide)
  have hxq : x ≡ 192 [MOD 253] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    change ((2^v : ℕ):ZMod 253) = _
    push_cast
    rw [pow_eq_pow_of_modEq hper (by decide : (2:ZMod 253)^110=1)]
    decide
  have hNq : 253 ∣ N := by
    have hr := (Nat.ModEq.rfl : 1 ≡ 1 [MOD 253])
    have hs := hxq.sub hx.le (by decide : 1≤192) hr
    have hN := (((((hs.mul ((hxq.pow 2).add_right 1)).mul ((hxq.pow 4).add_right 1)).mul
      ((hxq.pow 8).add_right 1)).mul ((hxq.pow 32).add_right 1)).add_left 1)
    exact Nat.modEq_zero_iff_dvd.mp (hN.trans (by decide))
  have h11 : 11 ∣ N := (by decide : 11 ∣ 253).trans hNq
  have h23 : 23 ∣ N := (by decide : 23 ∣ 253).trans hNq
  have hM : 23 ∣ 2^N-1 := by
    obtain ⟨b,hb⟩ := h11
    rw [hb,pow_mul]
    exact (by decide : 23 ∣ 2^11-1).trans (Nat.sub_one_dvd_pow_sub_one _ _)
  have hP : N-1=(x-1)*R := by dsimp [N,R]; rw [Nat.add_sub_cancel_left]; ring
  have hfac : (N-1)*((x+1)*(x^16+1))=2^(64*v)-1 := by
    rw [hP,mul_comm 64 v,pow_mul]
    change (x-1)*R*((x+1)*(x^16+1))=x^64-1
    apply Nat.eq_sub_of_add_eq
    apply Int.ofNat_inj.mp
    dsimp [R]
    push_cast [Nat.cast_sub hx.le]
    ring
  have ht : orderOf (2 : ZMod (N-1)) ∣ 64*v := (order_test _ _).mpr ⟨_,hfac.symm⟩
  have hdiv : 2^(32*v)+1 ∣ N-1 := by
    rw [hP,mul_comm 32 v,pow_mul]
    exact (dvd_mul_left (x^32+1) _).trans (dvd_mul_left R (x-1))
  have hm := (order_test (N-1) _).mp (dvd_refl (orderOf (2:ZMod (N-1))))
  have hback := (order_test (2^(32*v)+1) _).mpr (hdiv.trans hm)
  rw [fermat_order (by positivity : 0<32*v),show 2*(32*v)=64*v by ring] at hback
  have hR : R ≡ 1 [MOD x] := by
    have h0 := Nat.modEq_zero_iff_dvd.mpr (dvd_refl x)
    dsimp [R]
    simpa only [zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),zero_pow (by decide : 8≠0),
      zero_pow (by decide : 32≠0),zero_add,mul_one] using
      ((((h0.pow 2).add_right 1).mul ((h0.pow 4).add_right 1)).mul ((h0.pow 8).add_right 1)).mul ((h0.pow 32).add_right 1)
  have hxN : x ∣ N := by
    have hp := (hR.mul_left (x-1)).add_right 1
    rw [←hP,Nat.sub_add_cancel (by dsimp [N]; omega : 1≤N),mul_one,Nat.sub_add_cancel hx.le] at hp
    exact hp.dvd_iff (dvd_refl x) |>.mpr (dvd_refl x)
  have hg (b : ℕ) (hb : 4≤b) : b+6 ≤ 2^b := by
    induction b,hb using Nat.le_induction with
    | base => decide
    | succ b hb ih => rw [pow_succ]; omega
  have hd : 64*v ∣ x := by
    rw [show 64*v = 2^(u+6) by dsimp [v]; rw [pow_add 2 u 6]; ring]
    exact pow_dvd_pow 2 (hg u (by omega))
  exact ⟨hxq,hNq,Nat.dvd_gcd h23 hM,Nat.dvd_antisymm ht hback,hd.trans hxN⟩

end HaslerDoubleOmission
#print axioms HaslerDoubleOmission.family