import HaslerPrimeSuccessorWindow

namespace HaslerSingleTop
open private order_test from HaslerOrderInterface

/-- If the lower portion is an entire initial Mersenne block and only
the complete top layer follows it, its width is forced by the exact
dyadic part of k, even for composite odd part. -/
theorem prefix_width {k t a m : ℕ} (ht : 5 ≤ t) (hm : Odd m) (hk : k=2^t*m)
    (hpre : k-1 ∣ 2^(2^t)-1)
    (hshape : k-1=(2^a-1)*(2^(2^(t-1))+1)) :
    a=t ∧ ∃ I : ℕ, t=2^I := by
  let D := 2^t
  let b := 2^(t-1)
  let Y := 2^b
  have hD : 0 < D := by dsimp [D];positivity
  have hkp : 0 < k := hk ▸ Nat.mul_pos hD hm.pos
  have hY : 1 ≤ Y := Nat.one_le_pow _ _ (by decide)
  have htB : t+1 ≤ b := by
    have hh := (t-2).lt_two_pow_self
    have hz : 2^(t-2)*2=b := by rw [←pow_succ,show t-2+1=t-1 by omega]
    omega
  have hb2 : b*2=D := by change 2^(t-1)*2=2^t; rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have hsum : k=2^a+(2^a-1)*Y := by
    have hh := Nat.sub_add_cancel (Nat.one_le_pow a 2 (by decide))
    have hk' := Nat.sub_add_cancel hkp
    change k-1=(2^a-1)*(Y+1) at hshape
    rw [hshape] at hk';nlinarith only [hk',hh]
  have hY2 : 2^(t+1) ∣ (2^a-1)*Y := (pow_dvd_pow 2 htB).trans (dvd_mul_left Y _)
  have hka : 2^t ∣ k := hk ▸ dvd_mul_right _ _
  have hta : t ≤ a := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.dvd_add_iff_left ((pow_dvd_pow 2 (Nat.le_succ t)).trans hY2)).mpr (hsum ▸ hka))
  have hat : a=t := by
    by_contra hn
    have hd : 2^(t+1) ∣ k := hsum ▸ dvd_add (pow_dvd_pow 2 (by omega : t+1 ≤ a)) hY2
    rw [pow_succ,hk] at hd
    exact hm.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left hD hd)
  have hfac : (Y-1)*(Y+1)=2^D-1 := by
    apply Nat.eq_sub_of_add_eq
    rw [←hb2,pow_mul]
    change (Y-1)*(Y+1)+1=Y^2
    have hh := Nat.sub_add_cancel hY
    generalize Y-1=z at hh ⊢
    rw [←hh];ring
  rw [hshape,←hfac] at hpre
  have hdiv : 2^a-1 ∣ Y-1 := Nat.dvd_of_mul_dvd_mul_right (Nat.succ_pos Y) hpre
  have htb := (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < (2:ℕ))).mp hdiv
  obtain ⟨I,_,hI⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp htb
  exact ⟨hat,I,hat ▸ hI⟩

private theorem cycle36 {a v : ℕ} (ha : 2^a ≡ v [MOD 36]) (hv : v*2^6 ≡ v [MOD 36]) (j : ℕ) :
    2^(6*j+a) ≡ v [MOD 36] := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    rw [show 6*(j+1)+a=6*j+a+6 by omega,pow_add]
    exact (ih.mul_right _).trans hv

private theorem missing_three {q k m : ℕ} (hk : k ≡ 1 [MOD 3])
    (hc : ((2:ZMod q)^m)^3=1) (hn : (2:ZMod q)^m ≠ 1) : ¬q ∣ 2^k-1 := by
  intro h
  have hh := orderOf_dvd_iff_pow_eq_one.mp ((order_test q k).mpr h)
  have he := pow_eq_pow_of_modEq hk hc
  rw [pow_one,←pow_mul,mul_comm m k,pow_mul,hh,one_pow] at he
  exact hn he.symm

/-- The linear successor of the single-top family fails throughout
the even index class and the class of odd multiples of three. -/
theorem fails {I k : ℕ} (hI : 2 ≤ I) (hbad : 2 ∣ I ∨ 3 ∣ I)
    (hshape : let s := 2^I; let D := 2^s; k=(D-1)*2^(2^(s-1))+D) :
    (7 ∣ k+1 ∧ ¬7 ∣ 2^k-1) ∨ (109 ∣ k+1 ∧ ¬109 ∣ 2^k-1) := by
  let s := 2^I
  let D := 2^s
  let B := 2^(s-1)
  let Y := 2^B
  have hD : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
  have hs4 : 4 ∣ s := pow_dvd_pow 2 hI
  have hspos : 4 ≤ s := Nat.pow_le_pow_right (by decide : 0 < 2) hI
  have even3 {v : ℕ} (hv : 2 ∣ v) : 2^v ≡ 1 [MOD 3] := by
    obtain ⟨z,hz⟩ := hv
    rw [hz,pow_mul]
    simpa only [one_pow] using (by decide : 2^2 ≡ 1 [MOD 3]).pow z
  have s3 := even3 ((by decide : 2 ∣ 4).trans hs4)
  have k3 : k ≡ 1 [MOD 3] := by
    change k=(D-1)*Y+D at hshape
    rw [hshape]
    simpa only [Nat.sub_self,zero_mul,zero_add] using
      ((s3.sub_right hD (by decide : 1 ≤ 1)).mul_right Y).add s3
  have formula (q x y : ℕ) (hx : D ≡ x [MOD q]) (hy : Y ≡ y [MOD q]) (hxp : 1 ≤ x)
      (hc : (x-1)*y+x+1 ≡ 0 [MOD q]) : q ∣ k+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    change k=(D-1)*Y+D at hshape
    rw [hshape]
    exact ((((hx.sub_right hD hxp).mul hy).add hx).add_right 1).trans hc
  have raise {q v w L z : ℕ} (he : v ≡ w [MOD L]) (hp : (2:ZMod q)^L=1)
      (hw : (2:ZMod q)^w=(z:ZMod q)) : 2^v ≡ z [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact (pow_eq_pow_of_modEq he hp).trans hw
  by_cases h2 : 2 ∣ I
  · have hB3 : B ≡ 2 [MOD 3] := by
      have hodd : s-1=2*((s-2)/2)+1 := by omega
      change 2^(s-1) ≡ 2 [MOD 3]
      rw [hodd,pow_succ,pow_mul]
      simpa only [one_pow,one_mul] using ((by decide : 2^2 ≡ 1 [MOD 3]).pow ((s-2)/2)).mul_right 2
    refine Or.inl ⟨formula 7 2 4 (raise (even3 h2) (by decide) (by decide))
      (raise hB3 (by decide) (by decide)) (by decide) (by decide),
      missing_three (m:=1) k3 (by decide) (by decide)⟩
  · have h3 := hbad.resolve_left h2
    have hi6 : I=6*(I/6)+3 := by omega
    have hs36 : s ≡ 8 [MOD 36] := by
      change 2^I ≡ 8 [MOD 36]
      conv_lhs => rw [hi6]
      exact cycle36 (by decide) (by decide) _
    have hs8 : 8 ≤ s := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ I)
    have h6 := hs36.of_dvd (by decide : 6 ∣ 36)
    have hx : s-1=6*((s-8)/6)+7 := by change s%6=8%6 at h6;omega
    have hb36 : B ≡ 20 [MOD 36] := by
      change 2^(s-1) ≡ 20 [MOD 36];rw [hx]
      exact cycle36 (by decide) (by decide) _
    exact Or.inr ⟨formula 109 38 105 (raise hs36 (by decide) (by decide))
      (raise hb36 (by decide) (by decide)) (by decide) (by decide),
      missing_three (m:=12) k3 (by decide) (by decide)⟩

end HaslerSingleTop
#print axioms HaslerSingleTop.prefix_width
#print axioms HaslerSingleTop.fails
