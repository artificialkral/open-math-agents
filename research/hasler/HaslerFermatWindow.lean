import HaslerSemiprimeTop

namespace HaslerFermatWindow
open HaslerSemiprimeTop
open private order_test from HaslerOrderInterface

/-- Up to (H-1)P, the only positive multiples of H which are fourth
roots of unity modulo the prime P=Y²+1 are Y and Y², for H dividing Y. -/
theorem window {H Y k : ℕ} (hH : 2≤H) (hY : 1<Y) (hk : 1<k)
    (hHY : H∣Y) (hHk : H∣k) (hp : (Y^2+1).Prime)
    (hbound : k≤(H-1)*(Y^2+1)) (hdiv : Y^2+1 ∣ k^4-1) : k=Y ∨ k=Y^2 := by
  let P := Y^2+1
  let : Fact P.Prime := ⟨hp⟩
  have hpos : 0<P := hp.pos
  have hYP : Y<P := by dsimp [P]; nlinarith only [hY]
  have hY2 : Y^2<P := Nat.lt_succ_self _
  have hH1 := Nat.sub_add_cancel (show 1≤H by omega)
  have hper : k+Y^2 < H*P := by
    have hh : H*P = (H-1)*P+P := by rw [←Nat.add_one_mul,hH1]
    change k≤(H-1)*P at hbound
    omega
  have hsmall : k<H*P := by omega
  have hY2D : H∣Y^2 := hHY.trans (dvd_pow_self _ (by decide))
  have hcop : H.Coprime P := (hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have hle := Nat.le_of_dvd (by omega : 0<H) hd
    have := Nat.le_of_dvd (by omega : 0<Y) hHY
    omega)).symm
  have hr := (ZMod.natCast_eq_zero_iff _ P).mpr hdiv
  rw [Nat.cast_sub (Nat.one_le_pow 4 k hk.le),Nat.cast_pow,Nat.cast_one,sub_eq_zero] at hr
  have hroot : (k:ZMod P)^2=1 ∨ (k:ZMod P)^2= -1 :=
    sq_eq_one_iff.mp (by simpa only [←pow_mul] using hr)
  have hYm : (Y:ZMod P)^2= -1 := eq_neg_of_add_eq_zero_left (by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_zero_iff (Y^2+1) P).mpr (dvd_refl _))
  have same {w : ℕ} (hHw : H∣w) (hw : w<P) (he : (k:ZMod P)=(w:ZMod P)) : k=w := by
    have h1 : k≡w [MOD H] := (Nat.modEq_zero_iff_dvd.mpr hHk).trans (Nat.modEq_zero_iff_dvd.mpr hHw).symm
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1,h2⟩).eq_of_lt_of_lt hsmall
      (hw.trans_le (Nat.le_mul_of_pos_left _ (by omega)))
  have opp {w : ℕ} (hHw : H∣w) (hw : w≤Y^2) (he : (k:ZMod P)= -(w:ZMod P)) : False := by
    have hdP : P∣k+w := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination he)
    have hle := Nat.le_of_dvd (by omega : 0<k+w)
      (hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_add hHk hHw) hdP)
    omega
  rcases hroot with h1|h2
  · rcases sq_eq_one_iff.mp h1 with hpos|hneg
    · exact (opp hY2D le_rfl (by push_cast; linear_combination hpos+hYm)).elim
    · exact Or.inr (same hY2D hY2 (by push_cast; rw [hneg,hYm]))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h2.trans hYm.symm) with hpos|hneg
    · exact Or.inl (same hHY hYP hpos)
    · exact (opp hHY (by nlinarith only [hY]) hneg).elim

/-- One more descent for a semiprime top with a prime next layer. -/
theorem quarter {k t C q r : ℕ} (hk : 1<k)
    (hd : orderOf (2:ZMod (k-1))=2^((t+1)+2)) (hdk : 2^((t+1)+2)∣k)
    (hC : 2^(2^((t+1)+2))-1=(k-1)*C) (hi : (k+1)*(k^2+1)∣C)
    (hq : q.Prime) (hr : r.Prime) (hqr : q≤r)
    (hF : ((2:ℕ)^(2^(t+1)))^2+1=q*r) (hprev : ((2:ℕ)^(2^(t+1))+1).Prime) :
    (k+1)*(k^2+1) ∣ 2^(2^(t+1))-1 := by
  let Y := (2:ℕ)^(2^t)
  let X := (2:ℕ)^(2^(t+1))
  let S := (k+1)*(k^2+1)
  have hx : Y^2=X := by dsimp [X,Y]; rw [pow_succ 2 t,pow_mul]
  have hY : 1<Y := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have hX : 1<X := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have hke : 2∣k := (dvd_pow_self 2 (by omega : (t+1)+2≠0)).trans hdk
  have hn : ∀ b : ℕ, b < 2^((t+1)+2) → k≠2^b := by
    intro b hb he
    have hperiod := (order_test (k-1) b).mpr (by rw [he])
    have hl := Nat.le_of_dvd (show 0<b by by_contra! hz; rw [show b=0 by omega,pow_zero] at he; omega)
      (show 2^((t+1)+2)∣b by simpa [hd] using hperiod)
    omega
  have hkX := (HaslerInternalTop.split hk hd hC hi).1
  have hnot : ¬X+1∣k^4-1 := by
    intro h
    have hh := window (H:=2) (Y:=Y) (by decide) hY hk
      (dvd_pow_self 2 (pow_ne_zero _ (by decide))) hke (hx ▸ hprev)
      (by rw [hx]; change k≤X at hkX; omega) (hx ▸ h)
    rcases hh with h1|h2
    · exact hn (2^t) (Nat.pow_lt_pow_right (by decide) (by omega)) h1
    · exact hn (2^(t+1)) (Nat.pow_lt_pow_right (by decide) (by omega)) (h2.trans hx)
  have hcop : S.Coprime (X+1) := (hprev.coprime_iff_not_dvd.mpr (fun h => hnot (h.trans (by
    have h1 := Nat.sub_add_cancel hk.le
    refine ⟨k-1, Nat.sub_eq_of_eq_add ?_⟩
    dsimp [S]
    generalize k-1=w at h1 ⊢
    rw [←h1]; ring)))).symm
  obtain ⟨b,z,_,_,hm,_,_⟩ := descend hk hd hdk hC hi hq hr hqr hF
  have hfac : X^2-1=(X+1)*(X-1) := by
    apply Nat.sub_eq_of_eq_add
    have he := Nat.sub_add_cancel hX.le
    generalize X-1=w at he ⊢; rw [←he]; ring
  apply hcop.dvd_of_dvd_mul_left
  rw [←hfac]
  exact ⟨b*z,by dsimp only [X] at *; rw [hm]; dsimp [S]; ring⟩

end HaslerFermatWindow
#print axioms HaslerFermatWindow.window
#print axioms HaslerFermatWindow.quarter