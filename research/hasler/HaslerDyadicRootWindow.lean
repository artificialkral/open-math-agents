import HaslerPrimeSuccessorWindow

namespace HaslerDyadicRootWindow
open private order_test from HaslerOrderInterface

private theorem coordinates {s d x : ℕ} (hs : 1<s) (hd : 0<d) (hq : (s^d+1).Prime)
    (hx : (x:ZMod (s^d+1))^(2*d)=1) :
    ∃ i : ℕ, 0< i ∧ i≤d ∧
      ((x:ZMod (s^d+1))=(s:ZMod (s^d+1))^i ∨ (x:ZMod (s^d+1))= -(s:ZMod (s^d+1))^i) := by
  let q := s^d+1
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero (2*d) := ⟨by omega⟩
  have haxis : (s:ZMod q)^d = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (s^d+1) q).mpr (dvd_refl q)
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hwrap (i : ℕ) (hi : d ≤ i) : (s:ZMod q)^i= -(s:ZMod q)^(i-d) := by
    calc
      _ = (s:ZMod q)^(d+(i-d)) := by rw [Nat.add_sub_of_le hi]
      _ = _ := by rw [pow_add,haxis,neg_one_mul]
  have hprim : IsPrimitiveRoot (s:ZMod q) (2*d) := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply (orderOf_eq_iff (by omega : 0<2*d)).mpr
    refine ⟨?_,?_⟩
    · rw [two_mul,pow_add,haxis];simp
    intro i hi hpos he
    by_cases hil : i<d
    · have hh := (ZMod.natCast_eq_natCast_iff (s^i) 1 q).mp (by simpa using he)
      have hsmall : s^i<q := by dsimp [q]; have := Nat.pow_lt_pow_right hs hil; omega
      have hone : 1<q := by dsimp [q]; exact Nat.succ_lt_succ (pow_pos hs.le d)
      exact (one_lt_pow₀ hs hpos.ne').ne' (hh.eq_of_lt_of_lt hsmall hone)
    · rw [hwrap i (by omega)] at he
      have hh : q∣s^(i-d)+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
        push_cast; linear_combination -he)
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (Nat.succ_lt_succ
        (Nat.pow_lt_pow_right hs (show i-d<d by omega))) hh
  obtain ⟨i,hi,he⟩ := hprim.eq_pow_of_pow_eq_one hx
  rcases Nat.eq_zero_or_pos i with rfl|hi0
  · exact ⟨d,hd,le_rfl,Or.inr (by rw [←he,pow_zero,haxis,neg_neg])⟩
  by_cases hi' : i≤d
  · exact ⟨i,hi0,hi',Or.inl he.symm⟩
  · exact ⟨i-d,by omega,by omega,Or.inr (he.symm.trans (hwrap i (by omega)))⟩

private theorem signed_gap {L q x y : ℕ} (hx : 0<x) (hne : x≠y)
    (hcop : L.Coprime q) (hLx : L∣x) (hLy : L∣y)
    (hsign : (x:ZMod q)=(y:ZMod q) ∨ (x:ZMod q)= -(y:ZMod q)) :
    L*q≤x+y := by
  by_contra! h
  rcases hsign with he|he
  · have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨(Nat.modEq_zero_iff_dvd.mpr hLx).trans (Nat.modEq_zero_iff_dvd.mpr hLy).symm,
       (ZMod.natCast_eq_natCast_iff _ _ _).mp he⟩
    exact hne (hmod.eq_of_lt_of_lt (by omega) (by omega))
  · have hqy : q∣x+y := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [he,neg_add_cancel])
    exact Nat.not_dvd_of_pos_of_lt (by omega) h (hcop.mul_dvd_of_dvd_of_dvd (dvd_add hLx hLy) hqy)

/-- At a prime s^d+1, every 2d-th root of unity of the form 2^h is large
when s has an odd prime factor. The bound retains the full dyadic divisor of s.
It applies to arbitrary d and requires no Hasler divisibility assumption. -/
theorem dyadic_gap {s d a h : ℕ} (hs : 1<s) (hd : 2≤d) (hq : (s^d+1).Prime)
    (hn : ¬ ∃ j : ℕ, s=2^j) (ha : 2^a∣s) (hh : 0<h)
    (hpass : s^d+1 ∣ 2^((2*d)*h)-1) :
    2^a*(s^d+1) ≤ 2^h+s^(d-1) := by
  let q := s^d+1
  have hxp := orderOf_dvd_iff_pow_eq_one.mp ((order_test q _).mpr hpass)
  rw [Nat.mul_comm (2*d) h,pow_mul] at hxp
  obtain ⟨i,hi,hid,hsi⟩  := coordinates (x:=2^h) hs (by omega : 0<d) hq (by simpa using hxp)
  have hne : (2:ℕ)^h≠s^i := by
    intro he
    obtain ⟨n,_,hn'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show s∣2^h from he ▸ dvd_pow_self s hi.ne')
    exact hn ⟨n,hn'⟩
  have hqsize : s<q := by
    dsimp [q]
    have := Nat.pow_le_pow_right hs.le (show 1≤d by omega)
    simpa only [pow_one] using Nat.lt_succ_of_le this
  have aux (u : ℕ) (hus : 2^u∣s^i) (huh : u≤h) (huq : (2^u).Coprime q) :
      2^u*q ≤ 2^h+s^i :=
    signed_gap (pow_pos (by decide : 0<(2:ℕ)) h) hne huq (pow_dvd_pow 2 huh) hus
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hsi)
  have hcop (u : ℕ) (hh' : 2^u∣s^d) : (2^u).Coprime q := by
    apply Nat.Coprime.of_dvd_left hh'
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hsd := ha.trans (dvd_pow_self s (by omega : d≠0))
  have hsi' := ha.trans (dvd_pow_self s hi.ne')
  have ha' : a<h := by
    by_contra! hha
    have hdv := pow_dvd_pow 2 hha
    have H := aux h (hdv.trans hsi') le_rfl (hcop h (hdv.trans hsd))
    have hie := Nat.pow_le_pow_right hs.le hid
    have hx : 1<2^h := one_lt_pow₀ (by decide : 1<(2:ℕ)) hh.ne'
    dsimp [q] at H
    nlinarith only [H,hie,hx,Nat.mul_le_mul_right (s^d) (show 2≤2^h by omega),pow_pos (by omega : 0<s) d]
  by_cases hie : i<d
  · exact (aux a hsi' ha'.le (hcop a hsd)).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right hs.le (by omega)) _)
  · have he : i=d := by omega
    by_cases hzero : a=0
    · subst a
      have H := aux 0 (by simp) (by omega) (by simp)
      by_cases hsmall : 2^h<q
      · rw [he] at hsi
        have haNeg : (s:ZMod q)^d= -1 := by
          have hz := (ZMod.natCast_eq_zero_iff (s^d+1) q).mpr (dvd_refl q)
          push_cast at hz; exact eq_neg_of_add_eq_zero_left hz
        rw [haNeg,neg_neg] at hsi
        rcases hsi with hsi|hsi
        · have hdv : q∣2^h+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
            simp only [Nat.cast_add,Nat.cast_one,hsi,neg_add_cancel])
          have hle := Nat.le_of_dvd (Nat.succ_pos _) hdv
          exact (hne (by dsimp [q] at *; rw [he]; omega)).elim
        · have hx1 := (ZMod.natCast_eq_natCast_iff (2^h) 1 q).mp (by simpa using hsi)
          exact ((one_lt_pow₀ (by decide : 1<(2:ℕ)) hh.ne').ne'
            (hx1.eq_of_lt_of_lt hsmall (by omega))).elim
      · simp only [pow_zero,one_mul];omega
    · have hv : 2^(a+1)∣s^d := by
        have h2 : 2∣s := (dvd_pow_self 2 hzero).trans ha
        rw [pow_succ]
        exact (Nat.mul_dvd_mul ha h2).trans ((pow_two s) ▸ pow_dvd_pow s hd)
      have H := aux (a+1) (he ▸ hv) (by omega) (hcop _ hv)
      rw [pow_succ] at H
      have hq' : s^i < q := by rw [he];exact Nat.lt_succ_self _
      change 2^a*q ≤ 2^h+s^(d-1)
      rw [show 2^a*2*q=2^a*q+2^a*q by ring] at H
      have hb := Nat.le_mul_of_pos_left q (pow_pos (by decide : 0<(2:ℕ)) a)
      omega

end HaslerDyadicRootWindow
#print axioms HaslerDyadicRootWindow.dyadic_gap
